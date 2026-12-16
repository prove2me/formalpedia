-- Prove2me | Theorems.hex_86.hex_9c.Thm_GlobalTheory_TensRos_formEq_sig
-- name    : GlobalTheory.TensRos.formEq_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:23.927919+00:00
-- url     : https://prove2.me/theorems/869c8d30-5288-5571-9320-39e50f76cfd4
-- title:
--   Tens Ros: form Eq sig
-- statement:
--   The Tens Ros construction uses the form Eq sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorTensorPowerCorrespondsFormalSum.lean#L91-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorTensorPowerCorrespondsFormalSum.lean#L91-L123

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_7c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBaseStatement
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorTensorPowerCorrespondsFormalSum
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensRos
open GlobalTheory.TensBal GlobalTheory.TensAct
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem GlobalTheory.TensRos.formEq_sig (T : Tens D D' W) (A A' : Matrix (Fin r) (Fin r) ℤ) :
    FormEq (fun p : Fin 6 × ((Fin r × Fin r) × Fin 4) =>
        rosatiφ D'.P.A (matAct T A) (matAct T A') p.1 ≫ tensφ T.pr p.2)
      (fun p => rosatiε p.1 * tensε W p.2)
      (fun v : (sig W A A').support => (vecHom T v.1).left) (fun v => sig W A A' v.1) := by sorry
