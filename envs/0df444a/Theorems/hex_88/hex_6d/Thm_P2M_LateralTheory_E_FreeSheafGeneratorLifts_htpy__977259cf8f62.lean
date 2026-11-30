-- Prove2me | Theorems.hex_88.hex_6d.Thm_P2M_LateralTheory_E_FreeSheafGeneratorLifts_htpy__977259cf8f62
-- name    : P2M_LateralTheory_E_FreeSheafGeneratorLifts_htpy__977259cf8f62
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:38.361885+00:00
-- url     : https://prove2.me/theorems/886dd9a4-49b7-5840-9797-73652512e2a4
-- title:
--   P2 M Lateral Theory E Free Sheaf Generator Lifts htpy  977259cf8f62: P2 M Lateral Theory E Free Sheaf Generator Lifts htpy  977259cf8f62
-- statement:
--   The P2 M Lateral Theory E Free Sheaf Generator Lifts htpy  977259cf8f62 construction uses the P2 M Lateral Theory E Free Sheaf Generator Lifts htpy  977259cf8f62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L109-L122

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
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
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
variable {R : Type} [CommRing R] {I J K : Cx R}

theorem P2M_LateralTheory_E_FreeSheafGeneratorLifts_htpy__977259cf8f62 (μ μ' : Pair I J K) (H : HFam R I J K)
    (hH : ∀ (U : Scheme.{0}) (s t w : ℤ) (hw : s + t = w) (a : Sec (I.X s) U) (b : Sec (J.X t) U),
    μ.mul U s t w hw a b - μ'.mul U s t w hw a b =
      Sec.map (K.d (w - 1) w) (H U s t (w - 1) (by omega) a b) +
        H U (s + 1) t w (by omega) (Sec.map (I.d s (s + 1)) a) b +
        s.negOnePow • H U s (t + 1) w (by omega) a (Sec.map (J.d t (t + 1)) b))
    (U : Scheme.{0}) (s t w0 w s' t' : ℤ) (h : s + t = w) (h0 : s + t = w0 + 1)
    (hs : s + 1 = s') (ht : t + 1 = t') (a : Sec (I.X s) U) (b : Sec (J.X t) U) :
    Sec.map (K.d w0 w) (H U s t w0 h0 a b) = μ.mul U s t w h a b - μ'.mul U s t w h a b
      - H U s' t w (by omega) (Sec.map (I.d s s') a) b - s.negOnePow • H U s t' w (by omega) a (Sec.map (J.d t t') b) := by sorry

alias «LateralTheory».«E».«FreeSheafGeneratorLifts».«htpy'» := P2M_LateralTheory_E_FreeSheafGeneratorLifts_htpy__977259cf8f62
