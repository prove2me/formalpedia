-- Prove2me | Theorems.hex_6b.hex_68.Thm_Formalism_BasicNotions_CmpTie_Incl_eval_eq_of_isCrisDRF
-- name    : Formalism.BasicNotions.CmpTie.Incl.eval_eq_of_isCrisDRF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:47:43.54673+00:00
-- url     : https://prove2.me/theorems/6b680d4c-1ee2-5120-beb6-9a45d50a8873
-- title:
--   Incl: eval eq of is Cris DRF
-- statement:
--   The Incl construction uses the eval eq of is Cris DRF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/Bridge.lean#L32-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/Bridge.lean#L32-L92

import Definitions.hex_40.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ContinuousToBdRPlus
import Definitions.hex_99.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAToBdRPlusIff
import Definitions.hex_a7.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open Reformulated.AutPerF Ideal
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
  [IsAlgClosed (FractionRing R)]

theorem Formalism.BasicNotions.CmpTie.Incl.eval_eq_of_isCrisDRF {f : Bcris p R →+* BdR p R} (hf : IsCrisDRF f) (x : Acris p R) (y : BdRPlus p R)
    (hy : f (algebraMap (Acris p R) (Bcris p R) x) = algebraMap (BdRPlus p R) (BdR p R) y) (n : ℕ) :
    BdRPlus.eval p R n y = BdRPlus.eval p R n (Acris.toBdRPlus p R x) := by sorry
