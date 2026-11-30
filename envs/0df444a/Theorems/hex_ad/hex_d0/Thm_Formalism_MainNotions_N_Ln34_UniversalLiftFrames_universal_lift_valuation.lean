-- Prove2me | Theorems.hex_ad.hex_d0.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_universal_lift_valuation
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.universal_lift_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:02:47.618134+00:00
-- url     : https://prove2.me/theorems/add08bc4-4516-5719-b95d-566d4b0236fb
-- title:
--   Universal Lift Frames: universal lift valuation
-- statement:
--   The Universal Lift Frames construction uses the universal lift valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftValuationPoints.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftValuationPoints.lean#L23-L36

import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_ac.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U1r2Basis
import Definitions.hex_be.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftValuationPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.universal_lift_valuation (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : adm1 D HW F Cm) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ζ : ↥LL.1)
    (hpt : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ) :
    (∀ x y, x ∈ NcS ((HW l).W K 1 LL hG) T (c - 1) → y ∈ NcS ((HW l).W K 1 LL hG) T (c - 1) →
      valAt ((HW l).W K 1 LL hG) T c ζ (x + y) = valAt ((HW l).W K 1 LL hG) T c ζ x + valAt ((HW l).W K 1 LL hG) T c ζ y) ∧
    (∀ (a : ↥(OL LL)) x, x ∈ NcS ((HW l).W K 1 LL hG) T (c - 1) →
      valAt ((HW l).W K 1 LL hG) T c ζ (a • x) = algebraMap ↥(OL LL) ↥LL.1 a • valAt ((HW l).W K 1 LL hG) T c ζ x) := by sorry
