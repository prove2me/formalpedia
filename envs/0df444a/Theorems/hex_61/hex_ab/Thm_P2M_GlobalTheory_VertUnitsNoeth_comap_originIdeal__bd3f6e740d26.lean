-- Prove2me | Theorems.hex_61.hex_ab.Thm_P2M_GlobalTheory_VertUnitsNoeth_comap_originIdeal__bd3f6e740d26
-- name    : P2M_GlobalTheory_VertUnitsNoeth_comap_originIdeal__bd3f6e740d26
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:16.593068+00:00
-- url     : https://prove2.me/theorems/61ab9484-16a8-53cf-86ec-bf36b975545a
-- title:
--   P2 M Global Theory Vert Units Noeth comap origin Ideal  bd3f6e740d26: P2 M Global Theory Vert Units Noeth comap origin Ideal  bd3f6e740d26
-- statement:
--   The P2 M Global Theory Vert Units Noeth comap origin Ideal  bd3f6e740d26 construction uses the P2 M Global Theory Vert Units Noeth comap origin Ideal  bd3f6e740d26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L144-L150

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth
open GlobalTheory.NormalApprox

theorem P2M_GlobalTheory_VertUnitsNoeth_comap_originIdeal__bd3f6e740d26 (A T : Type) [CommRing A] [IsLocalRing A] [CommRing T] [IsLocalRing T]
    (i : A →+* T) [IsLocalHom i] :
    (GlobalTheory.KeyOriginCut.originIdeal T).comap (Polynomial.mapRingHom i) = GlobalTheory.KeyOriginCut.originIdeal A := by sorry

alias «GlobalTheory».«VertUnitsNoeth».«comap_originIdeal'» := P2M_GlobalTheory_VertUnitsNoeth_comap_originIdeal__bd3f6e740d26
