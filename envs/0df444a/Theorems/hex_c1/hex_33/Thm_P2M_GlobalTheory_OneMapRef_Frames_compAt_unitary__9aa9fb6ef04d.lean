-- Prove2me | Theorems.hex_c1.hex_33.Thm_P2M_GlobalTheory_OneMapRef_Frames_compAt_unitary__9aa9fb6ef04d
-- name    : P2M_GlobalTheory_OneMapRef_Frames_compAt_unitary__9aa9fb6ef04d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:15.996359+00:00
-- url     : https://prove2.me/theorems/c13377f7-a309-52d8-9ca6-7fce564c52cd
-- title:
--   P2 M Global Theory One Map Ref Frames comp At unitary  9aa9fb6ef04d: P2 M Global Theory One Map Ref Frames comp At unitary  9aa9fb6ef04d
-- statement:
--   The P2 M Global Theory One Map Ref Frames comp At unitary  9aa9fb6ef04d construction uses the P2 M Global Theory One Map Ref Frames comp At unitary  9aa9fb6ef04d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalNegFirstFamilyFrameCartanMove.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalNegFirstFamilyFrameCartanMove.lean#L42-L46

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
noncomputable section
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Frames
open GlobalTheory.Ker.ONBasis
variable {D : D7} {T : HSp D}

theorem P2M_GlobalTheory_OneMapRef_Frames_compAt_unitary__9aa9fb6ef04d {θ : InfFam D} (hθ : IsInfFam θ) (ρ : D.what₂.Tau) (g : GA D T) :
    (compAt θ ρ (Formalism.L2.Theta.mt T g))ᴴ * gramAt D T ρ * compAt θ ρ (Formalism.L2.Theta.mt T g) = gramAt D T ρ := by sorry

alias «GlobalTheory».«OneMapRef».«Frames».«compAt_unitary'» := P2M_GlobalTheory_OneMapRef_Frames_compAt_unitary__9aa9fb6ef04d
