-- Prove2me | Theorems.hex_a6.hex_1a.Thm_GlobalTheory_NL_CrystallineBase_push_class
-- name    : GlobalTheory.NL.CrystallineBase.push_class
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:17:41.595372+00:00
-- url     : https://prove2.me/theorems/a61a9d8d-b0ee-5354-ac85-2d63da4c78bc
-- title:
--   Crystalline Base: push class
-- statement:
--   The Crystalline Base construction uses the push class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L159-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L159-L187

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 2000000

theorem GlobalTheory.NL.CrystallineBase.push_class {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL) (H : Subgroup ↥(GK K))
    (H' : Subgroup ↥(GK K')) (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ H)
    (hm' : ∀ g : ↥H, ((g : ↥(GK K)) : GQ l) ∈ GK K') (htop : H' = ⊤)
    (cW cκ : ↥(latticeCocycles (resLat T H))) (c'' cκ' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')))
    (hW : ∀ g, (cW : ↥H → T.V) g = (c'' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap H H' hm' htop g))
    (hκ : ∀ g, (cκ' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) g = (cκ : ↥H → T.V) (eMap hle H H' hm g))
    (n : ℕ) (h : (Submodule.Quotient.mk c'' : LatticeCohomology (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')) =
      n • Submodule.Quotient.mk cκ') :
    (Submodule.Quotient.mk cW : LatticeCohomology (resLat T H)) = n • Submodule.Quotient.mk cκ := by sorry
