-- Prove2me | Theorems.hex_7c.hex_80.Thm_GlobalTheory_Mem_Col2_TypeLev_exists_lam
-- name    : GlobalTheory.Mem.Col2.TypeLev.exists_lam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:27.797881+00:00
-- url     : https://prove2.me/theorems/7c80c9d3-41c5-532f-bb24-2d1c3a61cd3d
-- title:
--   Type Lev: exists lam
-- statement:
--   The Type Lev construction uses the exists lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L359-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L359-L371

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6c.hex_0a.Thm_GlobalTheory_Mass_OnePlace_exists_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {κ κ' K : Type} [Field κ] [Field κ'] [Field K] {n k rS t : ℕ} {zl : Bool}

theorem GlobalTheory.Mem.Col2.TypeLev.exists_lam (e : κ ≃+* κ') (emb : K →+* ℂ) (l : Lev κ K n) (g : Matrix (Fin n) (Fin n) κ' → ℂ)
    (hH : ∀ M, M ∈ l.H ↔ M ∈ JSymG κ n k rS t zl) (hl : ∀ M : l.H, emb ((l.lam M : Kˣ) : K) = g (M.1.1.map e)) :
    ∃ lam : JSymG κ' n k rS t zl →* ℂˣ, (∀ M, ((lam M : ℂˣ) : ℂ) = g M.1.1) ∧
      (∀ M, M ∈ l.H ↔ bc e.toRingHom M ∈ JSymG κ' n k rS t zl) ∧
      ∀ M hM hM', ((lam ⟨bc e.toRingHom M, hM'⟩ : ℂˣ) : ℂ) = emb ((l.lam ⟨M, hM⟩ : Kˣ) : K) := by sorry
