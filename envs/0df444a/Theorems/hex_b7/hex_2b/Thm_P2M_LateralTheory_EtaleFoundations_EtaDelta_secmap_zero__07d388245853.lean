-- Prove2me | Theorems.hex_b7.hex_2b.Thm_P2M_LateralTheory_EtaleFoundations_EtaDelta_secmap_zero__07d388245853
-- name    : P2M_LateralTheory_EtaleFoundations_EtaDelta_secmap_zero__07d388245853
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:05.301213+00:00
-- url     : https://prove2.me/theorems/b72bc72f-a65f-51a2-b801-b75c04f9014c
-- title:
--   P2 M Lateral Theory Etale Foundations Eta Delta secmap zero  07d388245853: P2 M Lateral Theory Etale Foundations Eta Delta secmap zero  07d388245853
-- statement:
--   The P2 M Lateral Theory Etale Foundations Eta Delta secmap zero  07d388245853 construction uses the P2 M Lateral Theory Etale Foundations Eta Delta secmap zero  07d388245853 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L111-L112

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_EtaDelta_secmap_zero__07d388245853 {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} : Sec.map φ (0 : Sec F U) = 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«EtaDelta».«secmap_zero'» := P2M_LateralTheory_EtaleFoundations_EtaDelta_secmap_zero__07d388245853
