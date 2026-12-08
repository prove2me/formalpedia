-- Prove2me | Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_isClosed_unipotentRadical_atRealPlace_trivialAtPlace
-- name    : GlobalTheory.T.isClosed_unipotentRadical_atRealPlace_trivialAtPlace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:20:55.225906+00:00
-- url     : https://prove2.me/theorems/d77ebe68-ee2a-54ba-91aa-6f866755f3b5
-- title:
--   T: is Closed unipotent Radical at Real Place trivial At Place
-- statement:
--   The T construction uses the is Closed unipotent Radical at Real Place trivial At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlacStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlacStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ae.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlac
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_4a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlacStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f2.hex_e6.Thm_P2M_Formalism_MainNotions_GL3Columns_aux__atP_557297a2f0b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosed_unipotentRadical_atRealPlace_trivialAtPlace : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (τ : D.what₂.Tau), IsClosed (GlobalTheory.FibreAtTau.atP θ V C τ : Set (NI V C)) ∧ IsClosed (GlobalTheory.FibreAtTau.offP θ V C τ : Set (NI V C)) := by sorry
