-- Prove2me | Theorems.hex_8d.hex_d6.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockCapelli_decomp_G
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.decomp_G
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:45:12.858171+00:00
-- url     : https://prove2.me/theorems/8dd6a7a3-12d7-56ce-b181-02ac54d3c707
-- title:
--   Block Capelli: decomp G
-- statement:
--   The Block Capelli construction uses the decomp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapD.lean#L12-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapD.lean#L12-L129

import Definitions.hex_d3.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksCapC
import Definitions.hex_8e.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksCapD
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.CompanionTheory.CTFin GlobalTheory.BlockCap PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.decomp_G (G : Sm E (r + s))
    (hu : ∀ (x : BlockIx (r + s) r → Ad E) (g : GA E (r + s)), G.1 (unip x * g) = G.1 g)
    (mm : (E →+* ℂ) → Multiset ℂ) (hmm : ∀ τ, (mm τ).Nodup)
    (hcap : ∀ τ u, cap τ u G = ((mm τ).map (u + ·)).prod • G)
    {k : ℕ} (b : Fin k → Sm E r) (q : Fin k → Sm E s) (hb : ∀ i, IsAutForm (b i)) (hq : ∀ i, IsAutForm (q i))
    (hG : ∀ p, G.1 (lev (Ad E) r s p) = ∑ i, (b i).1 p.1 * (q i).1 p.2) :
    ∃ (S : Finset ((E →+* ℂ) → Multiset ℂ)) (x : ((E →+* ℂ) → Multiset ℂ) → (GA E r × GA E s → ℂ)),
      (∀ p, G.1 (lev (Ad E) r s p) = ∑ σ ∈ S, x σ p) ∧
      ∀ σ ∈ S, (∀ τ, σ τ ≤ mm τ ∧ Multiset.card (σ τ) = r) ∧
        (∀ m₂, ∃ θ ∈ zspan b, (∀ y, x σ (y, m₂) = θ.1 y) ∧
          ∀ τ w, cap τ w θ = ((σ τ).map (fun z => w + (s : ℂ) / 2 + z)).prod • θ) ∧
        (∀ m₁, ∃ θ ∈ zspan q, (∀ y, x σ (m₁, y) = θ.1 y) ∧
          ∀ τ w, cap τ w θ = ((mm τ - σ τ).map (fun z => w - (r : ℂ) / 2 + z)).prod • θ) := by sorry
