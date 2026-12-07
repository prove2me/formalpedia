-- Prove2me | Theorems.hex_54.hex_90.Thm_GlobalTheory_FinPl_sigR_algebraMap_decompAt
-- name    : GlobalTheory.FinPl.sigR_algebraMap_decompAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:41:25.04441+00:00
-- url     : https://prove2.me/theorems/54908c09-ccfb-5ce1-a3db-b324ee0f23a2
-- title:
--   Fin Pl: sig R algebra Map decomp At
-- statement:
--   The Fin Pl construction uses the sig R algebra Map decomp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicEqComponentAtPlaceMulOffPlace.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicEqComponentAtPlaceMulOffPlace.lean#L61-L63

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_88.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicEqComponentAtPlaceMulOffPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl
open GlobalTheory GlobalTheory.FinPl

theorem GlobalTheory.FinPl.sigR_algebraMap_decompAt {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) (r : R) : sigR R σ (algebraMap R (R ⊗[F] E) r) = algebraMap R (R ⊗[F] E) r := by sorry
