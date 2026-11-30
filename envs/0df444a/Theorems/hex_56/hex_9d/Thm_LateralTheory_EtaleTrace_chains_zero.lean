-- Prove2me | Theorems.hex_56.hex_9d.Thm_LateralTheory_EtaleTrace_chains_zero
-- name    : LateralTheory.EtaleTrace.chains_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:23.89473+00:00
-- url     : https://prove2.me/theorems/569dbf4e-4de3-5217-bb24-73b5e7d54620
-- title:
--   Etale Trace: chains zero
-- statement:
--   The Etale Trace construction uses the chains zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoprodInjPf.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoprodInjPf.lean#L47-L55

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_08.hex_4c.Def_Development_EtaleCohomology_EtaleTrace_LCoprodInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.chains_zero (R : Type) [CommRing R] (E : Scheme.{0}) (hZ : IsZero ((free R).obj (yoneda.obj E))) (p : ℤ) :
    IsZero (((chains R).obj (sch.obj E)).X p) := by sorry
