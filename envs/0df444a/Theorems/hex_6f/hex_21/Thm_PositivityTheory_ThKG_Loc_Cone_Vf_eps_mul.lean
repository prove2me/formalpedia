-- Prove2me | Theorems.hex_6f.hex_21.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_eps_mul
-- name    : PositivityTheory.ThKG.Loc.Cone.Vf.eps_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:56:54.700472+00:00
-- url     : https://prove2.me/theorems/6f213d24-53d9-5071-a988-04c79e37102c
-- title:
--   Vf: eps mul
-- statement:
--   The Vf construction uses the eps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/MemIntLocOfIdem.lean#L225-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/MemIntLocOfIdem.lean#L225-L226

import Definitions.hex_a7.hex_13.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExistsPowIdem
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.Cone.Vf.eps_mul : (eps v : AE F E) * eps v = eps v := by sorry
