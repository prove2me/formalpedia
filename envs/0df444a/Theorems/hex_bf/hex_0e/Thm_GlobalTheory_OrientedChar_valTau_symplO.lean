-- Prove2me | Theorems.hex_bf.hex_0e.Thm_GlobalTheory_OrientedChar_valTau_symplO
-- name    : GlobalTheory.OrientedChar.valTau_symplO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:02:12.862243+00:00
-- url     : https://prove2.me/theorems/bf0e19af-1aff-47e1-8e54-ca2e0e5d729a
-- title:
--   Oriented Char: val Tau sympl O
-- statement:
--   The Oriented Char construction uses the val Tau sympl O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StdCharacterHalfSymplecticFormRealPoint.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StdCharacterHalfSymplecticFormRealPoint.lean#L50-L54

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_8e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormula
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.OrientedChar
variable {D : D7}

theorem GlobalTheory.OrientedChar.valTau_symplO {θ : InfFam D} (hθ : IsInfFam θ) (S T : HSp D) (τ : D.what₂.Tau) (x y : WO S T) :
    valTau θ τ (symplO S T x y) = omAt S T τ (piW θ T S x τ) (piW θ T S y τ) := by sorry
