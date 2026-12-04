-- Prove2me | Theorems.hex_a3.hex_37.Thm_P2M_PositivityTheory_Rg_Rsw_L_LGoodEv_repr_map__cd78a3e4b17c
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LGoodEv_repr_map__cd78a3e4b17c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:29:55.073553+00:00
-- url     : https://prove2.me/theorems/a337254c-75a7-5dc8-8109-0a954f23a05d
-- title:
--   P2 M Positivity Theory Rg Rsw L LGood Ev repr map  cd78a3e4b17c: P2 M Positivity Theory Rg Rsw L LGood Ev repr map  cd78a3e4b17c
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LGood Ev repr map  cd78a3e4b17c construction uses the P2 M Positivity Theory Rg Rsw L LGood Ev repr map  cd78a3e4b17c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGoodEvA.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGoodEvA.lean#L18-L25

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_a2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SchwartzBruhatEqSumPure
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_fd.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGoodEvA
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGoodEv
variable {D : D7}

theorem P2M_PositivityTheory_Rg_Rsw_L_LGoodEv_repr_map__cd78a3e4b17c {F E R R' ι : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') (b : Module.Basis ι F E) (z : R ⊗[F] E) (k : ι) :
    (Algebra.TensorProduct.basis R' b).repr (Algebra.TensorProduct.map φ (AlgHom.id F E) z) k =
      φ ((Algebra.TensorProduct.basis R b).repr z k) := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LGoodEv».«repr_map'» := P2M_PositivityTheory_Rg_Rsw_L_LGoodEv_repr_map__cd78a3e4b17c
