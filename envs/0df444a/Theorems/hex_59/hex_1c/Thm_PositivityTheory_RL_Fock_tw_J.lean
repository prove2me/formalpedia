-- Prove2me | Theorems.hex_59.hex_1c.Thm_PositivityTheory_RL_Fock_tw_J
-- name    : PositivityTheory.RL.Fock.tw_J
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:05:02.616164+00:00
-- url     : https://prove2.me/theorems/591c783d-53e5-5139-9daf-56655fa01edd
-- title:
--   Fock: tw J
-- statement:
--   The Fock construction uses the tw J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L936-L938
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L936-L938

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
variable {P Q R S : ℕ} {W : Type}

theorem PositivityTheory.RL.Fock.tw_J (e : W → ℤˣ) (c : W → Matrix (Ix P Q) (Ix R S) ℂ) (p : W × Ln P Q R S) :
    tw (fun w => (((e w : ℤ) : ℂ) * I) • (Jm P Q * c w * Jm R S)) p = ((e p.1 : ℤ) : ℂ) * I * tw c p := by sorry
