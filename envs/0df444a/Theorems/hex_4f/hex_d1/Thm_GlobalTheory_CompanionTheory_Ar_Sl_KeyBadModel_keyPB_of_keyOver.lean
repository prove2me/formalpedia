-- Prove2me | Theorems.hex_4f.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyBadModel_keyPB_of_keyOver
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel.keyPB_of_keyOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:05.958269+00:00
-- url     : https://prove2.me/theorems/4fd11b62-ce41-5ba4-ac47-7eba93043506
-- title:
--   Key Bad Model: key PB of key Over
-- statement:
--   The Key Bad Model construction uses the key PB of key Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/KeyPBOfKeyOver.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/KeyPBOfKeyOver.lean#L28-L34

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_e6.hex_67.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyPBOfKeyOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel.keyPB_of_keyOver {R K : Type} [CommRing R] [Field K] (f : R →+* K) (t : SAB H (Sp R)) (th : t.PP.L.Sec)
    (x : KeyIn K) (v : Fin x.P.g → (epsR R ⟶ t.G)) (hv hab hd hs ha hk hth) (h : KeyOver f t th x v) :
    KeyPB x (keyInOf t th x.P.g x.g_pos v hv hab hd hs ha hk hth) f := by sorry
