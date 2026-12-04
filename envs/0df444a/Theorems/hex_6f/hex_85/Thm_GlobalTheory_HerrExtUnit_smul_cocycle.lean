-- Prove2me | Theorems.hex_6f.hex_85.Thm_GlobalTheory_HerrExtUnit_smul_cocycle
-- name    : GlobalTheory.HerrExtUnit.smul_cocycle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:18:34.284211+00:00
-- url     : https://prove2.me/theorems/6f855db4-2d69-524c-b8b4-8c6ee96f0f83
-- title:
--   Herr Ext Unit: smul cocycle
-- statement:
--   The Herr Ext Unit construction uses the smul cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulCocycle.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulCocycle.lean#L28-L31

import Mathlib
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Definitions.hex_8d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation TensorProduct
open GlobalTheory GlobalTheory.HerrExtUnit

theorem GlobalTheory.HerrExtUnit.smul_cocycle (S : Sit) {T Tp : LocLat S.G S.Qp S.LL S.O} (ι : LatHom T.L Tp.L) (x : T.V)
    (g : S.G) (et : Tp.V) (hx : ι.f x = Tp.ρ g et - et) (b : S.O) :
    ι.f (b • x) = Tp.ρ g (b • et) - b • et := by sorry
