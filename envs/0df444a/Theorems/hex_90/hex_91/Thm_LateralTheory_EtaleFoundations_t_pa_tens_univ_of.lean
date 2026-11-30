-- Prove2me | Theorems.hex_90.hex_91.Thm_LateralTheory_EtaleFoundations_t_pa_tens_univ_of
-- name    : LateralTheory.EtaleFoundations.t_pa_tens_univ_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:59.492203+00:00
-- url     : https://prove2.me/theorems/909153cb-499e-50fb-ab09-21f1e521d06d
-- title:
--   Etale Foundations: t pa tens univ of
-- statement:
--   The Etale Foundations construction uses the t pa tens univ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaTensUnivPf.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaTensUnivPf.lean#L135-L139

import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
import Definitions.hex_86.hex_87.Def_Development_EtaleCohomology_TateTwists_TPaTensUnivPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.t_pa_tens_univ_of : t_pa_tens_univ := by sorry
