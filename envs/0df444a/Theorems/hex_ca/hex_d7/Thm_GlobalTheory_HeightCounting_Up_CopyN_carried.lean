-- Prove2me | Theorems.hex_ca.hex_d7.Thm_GlobalTheory_HeightCounting_Up_CopyN_carried
-- name    : GlobalTheory.HeightCounting.Up.CopyN.carried
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:26:49.075545+00:00
-- url     : https://prove2.me/theorems/cad7f1f8-78c8-5861-a25c-177e22811fc4
-- title:
--   Copy N: carried
-- statement:
--   The Copy N construction uses the carried property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaPsi.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaPsi.lean#L45-L51

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain GlobalTheory.HeightCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeightCounting.Up.CopyN.carried {D D' : D7} {N : TwNew D'} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0} (h : CopyN D N ι e) :
    Carried D N.toD7 := by sorry
