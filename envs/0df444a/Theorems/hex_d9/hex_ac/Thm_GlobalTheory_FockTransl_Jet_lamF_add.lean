-- Prove2me | Theorems.hex_d9.hex_ac.Thm_GlobalTheory_FockTransl_Jet_lamF_add
-- name    : GlobalTheory.FockTransl.Jet.lamF_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:25:53.47863+00:00
-- url     : https://prove2.me/theorems/d9acef8e-f23b-5ec8-bf5e-0c9f16e6abb0
-- title:
--   Jet: lam F add
-- statement:
--   The Jet construction uses the lam F add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorMultiplierAntilinear.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorMultiplierAntilinear.lean#L153-L157

import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorMultiplierAntilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl GlobalTheory.FockTransl.Jet
open Complex
variable {D : D7}

theorem GlobalTheory.FockTransl.Jet.lamF_add {S T : HSp D} (A : GlobalTheory.ChainFr.Fr S) (B : GlobalTheory.ChainFr.Fr T) (l : DVar D.what₂.Tau S.rank T.rank)
    (z w : VCx D.what₂.Tau S.rank T.rank) : lamF A B l (z + w) = lamF A B l z + lamF A B l w := by sorry
