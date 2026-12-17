-- Prove2me | Theorems.hex_93.hex_2d.Thm_GlobalTheory_VacLine_eq_smul_of_lift
-- name    : GlobalTheory.VacLine.eq_smul_of_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:20:55.642043+00:00
-- url     : https://prove2.me/theorems/932d66b2-243d-5224-8d50-4127b2bee5fe
-- title:
--   Vac Line: eq smul of lift
-- statement:
--   The Vac Line construction uses the eq smul of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovedVacuumReads.lean#L199-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovedVacuumReads.lean#L199-L223

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairUnitModulusFactor
import Definitions.hex_e5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslation
import Definitions.hex_7c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockVacuumOfReadsGaussianEntireStatement
import Definitions.hex_fc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairMovesPhasedHeisenbergTranslateStatement
import Definitions.hex_6e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedVacuumReads
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.NormSum.VacMove
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.VacLine

theorem GlobalTheory.VacLine.eq_smul_of_lift {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) {N N' : ℕ}
    {e0 : VC D N N' → ℂ} (he : e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N')) (W : WeilO D cc δ N N' e0)
    (g : GA D N) (g' : GA D N') {G : VC D N N' → ℂ} (hG : Differentiable ℂ G)
    (hlift : ∀ z : Matrix (Fin N') (Fin N) D.host.E, Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ z) e0 = e0 →
      ∃ m : ℕ, 0 < m ∧ ∀ z', CloseTo D cc m (g : GL (Fin N) (AE D)) (g' : GL (Fin N') (AE D)) z z' →
        G = Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ z') G) :
    ∃ c : ℂ, G = c • W.Om g g' e0 := by sorry
