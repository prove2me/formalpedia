-- Prove2me | Theorems.hex_76.hex_49.Thm_GlobalTheory_HeightCounting_SerMove_FormsMove_coord_eq_iff
-- name    : GlobalTheory.HeightCounting.SerMove.FormsMove.coord_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:07:44.405999+00:00
-- url     : https://prove2.me/theorems/7649fc37-7d12-585a-96d3-a8aee12cf78c
-- title:
--   Forms Move: coord eq iff
-- statement:
--   The Forms Move construction uses the coord eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalFormsLinkedConstructionStatesIdentified.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalFormsLinkedConstructionStatesIdentified.lean#L16-L22

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_74.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesRationalFormsCorrespondCoordinatewisStatement
import Definitions.hex_10.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesSupLatticeMemIffCoordinateImageStatement
import Definitions.hex_a5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCorrespondingFormsSameAdelicFunctionStatement
import Definitions.hex_6f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesGeometricActionsCorrespondStatement
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFiniteGroupCharactersCorrespondStatement
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalFormsLinkedConstructionStatesIdentified
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.FormsMove

theorem GlobalTheory.HeightCounting.SerMove.FormsMove.coord_eq_iff {L L' : Type} [Field L] [Field L'] (ι : L →+* L') {n n' : ℕ} (hn : n = n') {a b : Fin n → L}
    {a' b' : Fin n' → L'} (ha : ∀ (k : Fin n) (k' : Fin n'), (k : ℕ) = k' → a' k' = ι (a k))
    (hb : ∀ (k : Fin n) (k' : Fin n'), (k : ℕ) = k' → b' k' = ι (b k)) : a = b ↔ a' = b' := by sorry
