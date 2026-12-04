-- Prove2me | Theorems.hex_86.hex_13.Thm_GlobalTheory_RootExch_PosLinear_isLocallyConstant_of_lvl
-- name    : GlobalTheory.RootExch.PosLinear.isLocallyConstant_of_lvl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:20:56.869422+00:00
-- url     : https://prove2.me/theorems/86131ee7-80fa-59ca-9472-1e19cc4131fc
-- title:
--   Pos Linear: is Locally Constant of lvl
-- statement:
--   The Pos Linear construction uses the is Locally Constant of lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteBesselPeriodSesquilinear.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteBesselPeriodSesquilinear.lean#L101-L111

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuous
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Definitions.hex_e9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentityStatement
import Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.RootExch.PosLinear.isLocallyConstant_of_lvl {β : GA D B → ℂ} (h : Lvl β) (H : Subgroup (GA D B)) (hH : H ≤ GfC B) (g : GA D B) :
    IsLocallyConstant fun u : H => β ((u : GA D B) * g) := by sorry
