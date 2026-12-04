-- Prove2me | Theorems.hex_c7.hex_22.Thm_GlobalTheory_NL_CrystallineBase_pull_f
-- name    : GlobalTheory.NL.CrystallineBase.pull_f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:16:17.640598+00:00
-- url     : https://prove2.me/theorems/c722f718-c578-55ff-bd9f-7359f7ad7743
-- title:
--   Crystalline Base: pull f
-- statement:
--   The Crystalline Base construction uses the pull f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L113-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L113-L124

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

theorem GlobalTheory.NL.CrystallineBase.pull_f (P : LocPrime l) {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL)
    (H : Subgroup ↥(GK K)) (H' : Subgroup ↥(GK K'))
    (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ H)
    (c : ↥H → T.V) (c' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (hc : ∀ g, c' g = c (eMap hle H H' hm g))
    (x : T.V ⊗[ℚ_[l]] P.R.B) (hx : ∀ g : ↥H, c g ⊗ₜ[ℚ_[l]] (1 : P.R.B) = actVB (P.PD K) T.ρ g x - x) :
    ∀ g : ↥H', c' g ⊗ₜ[ℚ_[l]] (1 : P.R.B) =
      actVB (P.PD K') (resLt (K := K) (K' := K') (LL := LL) hle T).ρ g (@id ((resLt (K := K) (K' := K') (LL := LL) hle T).V ⊗[ℚ_[l]] P.R.B) x) - @id ((resLt (K := K) (K' := K') (LL := LL) hle T).V ⊗[ℚ_[l]] P.R.B) x := by sorry
