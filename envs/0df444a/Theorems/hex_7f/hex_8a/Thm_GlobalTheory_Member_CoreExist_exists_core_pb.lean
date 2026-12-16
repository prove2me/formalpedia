-- Prove2me | Theorems.hex_7f.hex_8a.Thm_GlobalTheory_Member_CoreExist_exists_core_pb
-- name    : GlobalTheory.Member.CoreExist.exists_core_pb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:35.557263+00:00
-- url     : https://prove2.me/theorems/7f8a0a2d-f8fd-5850-92e8-f63d6c2d89c8
-- title:
--   Core Exist: exists core pb
-- statement:
--   The Core Exist construction uses the exists core pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCorePb.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsCorePb.lean#L32-L39

import Mathlib
import Definitions.hex_0d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsParPinsCanon
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HeckeCharacterFamilyConductorStatement
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member GlobalTheory.Member.CoreExist

theorem GlobalTheory.Member.CoreExist.exists_core_pb (D : D7) (hO : OFull D) (hZ : OZeta D) (hV : VolTieG D)
    (pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K))
    (hg : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal) :
    ∃ T : CoreJ D, LawsJ T ∧ LawsCore T.toCore ∧ T.Q.Canon ∧ T.pb = pb := by sorry
