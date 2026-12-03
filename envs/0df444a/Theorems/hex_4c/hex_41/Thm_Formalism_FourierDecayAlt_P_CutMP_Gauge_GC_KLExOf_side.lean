-- Prove2me | Theorems.hex_4c.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExOf_side
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf.side
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:24.251869+00:00
-- url     : https://prove2.me/theorems/4c41910f-be00-531c-a687-c6d99e24f80d
-- title:
--   KLEx Of: side
-- statement:
--   The KLEx Of construction uses the side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLExistsOf.lean#L15-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLExistsOf.lean#L15-L44

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_e1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf
noncomputable section
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExA

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLExOf.side {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {n r : ℕ}
    {z e : Fin (2 * r + (n + 1) + 1) → ℂ} {π : Mx (n + 1) r → (W →L[ℂ] W)} {u : ℕ → ℝ} {β : ℂ}
    {L : Fin (n + 1) → ℤ} (hz : inWb (n + 1) r z) (hT : 0 < Tz (n + 1) r z) (hty : IsType (n + 1) r z π u)
    (hL : StrictAnti L)
    (hu : ∀ j : Fin (n + 1), (u ((j : ℕ) + 1) : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = β + (L j : ℂ))
    (he : inWb (n + 1) r e) (hez : herm (Hpk (n + 1) r) e z = 0) (hee : herm (Hpk (n + 1) r) e e = 1)
    {Bs₀ : Fin n → Fin (2 * r + (n + 1) + 1) → ℂ} (hB₀ : IsFrameOf (n + 1) r [z, e] Bs₀) :
    GlRel (EB π Bs₀) ∧ DirectSum.IsInternal (fun M : {M : Fin n → ℤ // Box L M} => CapSp (EB π Bs₀) (shf β M.1)) ∧
      ∀ M : {M : Fin n → ℤ // Box L M}, CapSp (EB π Bs₀) (shf β M.1) ≠ ⊥ ∧
        ∀ S' : Submodule ℂ W, S' ≤ CapSp (EB π Bs₀) (shf β M.1) → Stab (EB π Bs₀) S' →
          S' = ⊥ ∨ S' = CapSp (EB π Bs₀) (shf β M.1) := by sorry
