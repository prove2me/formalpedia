-- Prove2me | Theorems.hex_80.hex_1c.Thm_P2M_LateralTheory_EtaleFoundations_EtaDelta_ev_zero__322cba2b112f
-- name    : P2M_LateralTheory_EtaleFoundations_EtaDelta_ev_zero__322cba2b112f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:56.465257+00:00
-- url     : https://prove2.me/theorems/801cd3cd-ebb3-5e79-b69f-6b50a7fefae4
-- title:
--   P2 M Lateral Theory Etale Foundations Eta Delta ev zero  322cba2b112f: P2 M Lateral Theory Etale Foundations Eta Delta ev zero  322cba2b112f
-- statement:
--   The P2 M Lateral Theory Etale Foundations Eta Delta ev zero  322cba2b112f construction uses the P2 M Lateral Theory Etale Foundations Eta Delta ev zero  322cba2b112f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L54-L57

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

theorem P2M_LateralTheory_EtaleFoundations_EtaDelta_ev_zero__322cba2b112f {E : Spc} {I : Cx R} {n : ℤ} (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«EtaDelta».«ev_zero'» := P2M_LateralTheory_EtaleFoundations_EtaDelta_ev_zero__322cba2b112f
