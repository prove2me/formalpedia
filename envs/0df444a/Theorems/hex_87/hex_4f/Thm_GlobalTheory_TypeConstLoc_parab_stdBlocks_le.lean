-- Prove2me | Theorems.hex_87.hex_4f.Thm_GlobalTheory_TypeConstLoc_parab_stdBlocks_le
-- name    : GlobalTheory.TypeConstLoc.parab_stdBlocks_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:59:02.430736+00:00
-- url     : https://prove2.me/theorems/874f2599-0a6c-5c88-bcfd-3118c10cb74b
-- title:
--   Type Const Loc: parab std Blocks le
-- statement:
--   The Type Const Loc construction uses the parab std Blocks le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeFunctionConstantTermVanishSplitPlace.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeFunctionConstantTermVanishSplitPlace.lean#L71-L81

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.SplitWeil
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (radical)
noncomputable section
open GlobalTheory GlobalTheory.TypeConstLoc
open GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic ValuativeRel
variable {R : Type} [CommRing R] {a b r : ℕ}

theorem GlobalTheory.TypeConstLoc.parab_stdBlocks_le (h : a + b = r) (h' : ∑ c, ![a, b] c = r) :
    parab R (stdBlocks ![a, b] h') ≤ stdMaxParab R h := by sorry
