-- Prove2me | Theorems.hex_5f.hex_2d.Thm_GlobalTheory_TypeConstLoc_mem_unipRad_iff_radical
-- name    : GlobalTheory.TypeConstLoc.mem_unipRad_iff_radical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:00:37.73823+00:00
-- url     : https://prove2.me/theorems/5f2da83c-2f40-58b3-84ce-47296ae90b19
-- title:
--   Type Const Loc: mem unip Rad iff radical
-- statement:
--   The Type Const Loc construction uses the mem unip Rad iff radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeFunctionConstantTermVanishSplitPlace.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeFunctionConstantTermVanishSplitPlace.lean#L22-L34

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.TypeConstLoc.mem_unipRad_iff_radical {α : Type} {m : α → Type} [Fintype α] [LinearOrder α]
    [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)] {e : (Σ c, m c) ≃ Fin r}
    (he : ∀ i j : Fin r, blk e i < blk e j ↔ (i : ℕ) < a ∧ a ≤ (j : ℕ)) {g : GL (Fin r) R} :
    g ∈ unipRad R e ↔ g ∈ radical R r a := by sorry
