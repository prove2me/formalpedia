-- Prove2me | Theorems.hex_d9.hex_cb.Thm_P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_basis_repr_map__909b3dfecb62
-- name    : P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_basis_repr_map__909b3dfecb62
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:00.123506+00:00
-- url     : https://prove2.me/theorems/d9cb1d4c-dec0-5c9e-8cd5-4ef526c32a71
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Theta Dict R Pure A basis repr map  909b3dfecb62: P2 M Positivity Theory Siegel Weil Formula Theta Dict R Pure A basis repr map  909b3dfecb62
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Theta Dict R Pure A basis repr map  909b3dfecb62 construction uses the P2 M Positivity Theory Siegel Weil Formula Theta Dict R Pure A basis repr map  909b3dfecb62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/BasisReprMap.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/BasisReprMap.lean#L15-L21

import Definitions.hex_92.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_RelReal
import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {k : Type} [Field k] {R S B : Type} [CommRing R] [CommRing S] [CommRing B] [Algebra k R] [Algebra k S]
  [Algebra k B]

theorem P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_basis_repr_map__909b3dfecb62 {J : Type} (b : Module.Basis J k B) (ρ : R →ₐ[k] S) (x : R ⊗[k] B) (i : J) :
    (Algebra.TensorProduct.basis S b).repr (Algebra.TensorProduct.map ρ (AlgHom.id k B) x) i =
      ρ ((Algebra.TensorProduct.basis R b).repr x i) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«ThetaDictR».«PureA».«basis_repr_map'» := P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_basis_repr_map__909b3dfecb62
