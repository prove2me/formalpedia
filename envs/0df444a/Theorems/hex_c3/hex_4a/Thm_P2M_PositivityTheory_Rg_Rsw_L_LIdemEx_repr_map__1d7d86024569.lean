-- Prove2me | Theorems.hex_c3.hex_4a.Thm_P2M_PositivityTheory_Rg_Rsw_L_LIdemEx_repr_map__1d7d86024569
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LIdemEx_repr_map__1d7d86024569
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:27:38.901496+00:00
-- url     : https://prove2.me/theorems/c34a8f18-1723-5dc6-8949-1df9e5de8c65
-- title:
--   P2 M Positivity Theory Rg Rsw L LIdem Ex repr map  1d7d86024569: P2 M Positivity Theory Rg Rsw L LIdem Ex repr map  1d7d86024569
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LIdem Ex repr map  1d7d86024569 construction uses the P2 M Positivity Theory Rg Rsw L LIdem Ex repr map  1d7d86024569 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LIdemEx.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LIdemEx.lean#L19-L26

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LIdemEx
variable {D : D7}

theorem P2M_PositivityTheory_Rg_Rsw_L_LIdemEx_repr_map__1d7d86024569 {F E R R' ι : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') (b : Module.Basis ι F E) (z : R ⊗[F] E) (k : ι) :
    (Algebra.TensorProduct.basis R' b).repr (Algebra.TensorProduct.map φ (AlgHom.id F E) z) k =
      φ ((Algebra.TensorProduct.basis R b).repr z k) := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LIdemEx».«repr_map'» := P2M_PositivityTheory_Rg_Rsw_L_LIdemEx_repr_map__1d7d86024569
