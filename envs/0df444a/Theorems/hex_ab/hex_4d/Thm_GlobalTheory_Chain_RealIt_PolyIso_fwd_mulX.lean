-- Prove2me | Theorems.hex_ab.hex_4d.Thm_GlobalTheory_Chain_RealIt_PolyIso_fwd_mulX
-- name    : GlobalTheory.Chain.RealIt.PolyIso.fwd_mulX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:14:39.844028+00:00
-- url     : https://prove2.me/theorems/ab4dbcc2-1fc9-5740-b07a-4868d1c41c3e
-- title:
--   Poly Iso: fwd mul X
-- statement:
--   The Poly Iso construction uses the fwd mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFockPolynomialIsoUnitaryPair.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFockPolynomialIsoUnitaryPair.lean#L67-L69

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_66.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.PolyIso
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix
variable {p q r s a b : ℕ} (ε : Fin a → Bool) (ε' : Fin b → Bool) (e : Ix p q ≃ Fin a) (e' : Ix r s ≃ Fin b)
variable {ε ε' e e'}

theorem GlobalTheory.Chain.RealIt.PolyIso.fwd_mulX (c : Ix r s) (x : Ix p q) (P : LPol b a) :
    fwd ε e e' (sgn (ε (e x)) • (X (e' c, e x) * P)) = X (x, c) * fwd ε e e' P := by sorry
