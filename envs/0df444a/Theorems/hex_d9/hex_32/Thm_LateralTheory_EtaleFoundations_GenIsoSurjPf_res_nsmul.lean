-- Prove2me | Theorems.hex_d9.hex_32.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_res_nsmul
-- name    : LateralTheory.EtaleFoundations.GenIsoSurjPf.res_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:55:28.579606+00:00
-- url     : https://prove2.me/theorems/d932b66a-d441-4e42-9cdf-104821236347
-- title:
--   Gen Iso Surj Pf: res nsmul
-- statement:
--   The Gen Iso Surj Pf construction uses the res nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistLocalGenerationAndRootCompatOfPart.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistLocalGenerationAndRootCompatOfPart.lean#L17-L19

import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf

theorem LateralTheory.EtaleFoundations.GenIsoSurjPf.res_nsmul {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (c : ℕ) (x : Sec F U) :
    Sec.res g (c • x) = c • Sec.res g x := by sorry
