-- Prove2me | Theorems.hex_64.hex_b8.Thm_P2M_LateralTheory_E_EmbedNonDeg__int_A_f831866ff3b8
-- name    : P2M_LateralTheory_E_EmbedNonDeg__int_A_f831866ff3b8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:06.379961+00:00
-- url     : https://prove2.me/theorems/64b8f0d4-f818-5f0a-a49f-66b0445ed398
-- title:
--   P2 M Lateral Theory E Embed Non Deg  int A f831866ff3b8: P2 M Lateral Theory E Embed Non Deg  int A f831866ff3b8
-- statement:
--   The P2 M Lateral Theory E Embed Non Deg  int A f831866ff3b8 construction uses the P2 M Lateral Theory E Embed Non Deg  int A f831866ff3b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L34-L40

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂

theorem P2M_LateralTheory_E_EmbedNonDeg__int_A_f831866ff3b8 {A S K : Type} [CommRing A] [CommRing S] [Field K] [Algebra A K]
    (f : A →+* S) (hf : f.IsIntegral) (φ : S →+* K) (hc : ∀ a, φ (f a) = algebraMap A K a) (x : S) :
    IsIntegral A (φ x) := by sorry

alias «LateralTheory».«E».«EmbedNonDeg₂».«int_A» := P2M_LateralTheory_E_EmbedNonDeg__int_A_f831866ff3b8
