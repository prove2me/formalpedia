-- Prove2me | Theorems.hex_7a.hex_46.Thm_LateralTheory_E_FiltGenPf_FiltGen_of
-- name    : LateralTheory.E.FiltGenPf.FiltGen_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:22.03857+00:00
-- url     : https://prove2.me/theorems/7a469154-56e1-5821-bf90-2e81539412d1
-- title:
--   Filt Gen Pf: Filt Gen of
-- statement:
--   The Filt Gen Pf construction uses the Filt Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L164-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L164-L208

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.FiltGenPf
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem LateralTheory.E.FiltGenPf.FiltGen_of : LateralTheory.E.CechFiltPf.FiltGen.{u, v} := by sorry
