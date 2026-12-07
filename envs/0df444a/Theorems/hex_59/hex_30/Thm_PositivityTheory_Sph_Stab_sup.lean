-- Prove2me | Theorems.hex_59.hex_30.Thm_PositivityTheory_Sph_Stab_sup
-- name    : PositivityTheory.Sph.Stab.sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:12.241597+00:00
-- url     : https://prove2.me/theorems/59301b3d-4c2a-59cb-b93b-dc73ab5d56a9
-- title:
--   Stab: sup
-- statement:
--   The Stab construction uses the sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaSubSup.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaSubSup.lean#L19-L23

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
variable {S A : Submodule ℂ V} {U : Set H} {T : H → Module.End ℂ V}

theorem PositivityTheory.Sph.Stab.sup {P P' : Submodule ℂ V} (h : Stab S A U T P) (h' : Stab S A U T P') : Stab S A U T (P ⊔ P') := by sorry
