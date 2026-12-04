-- Prove2me | Theorems.hex_87.hex_33.Thm_GlobalTheory_HeightCounting_FormsStep_phiKop_eGT_piKop_eq_zero
-- name    : GlobalTheory.HeightCounting.FormsStep.phiKop_eGT_piKop_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:37:22.547877+00:00
-- url     : https://prove2.me/theorems/8733ea0d-cdce-5bc0-948b-35e2e1f6d495
-- title:
--   Forms Step: phi Kop e GT pi Kop eq zero
-- statement:
--   The Forms Step construction uses the phi Kop e GT pi Kop eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeIdempotentProjectorVanishingBaseChangeTwist.lean#L41-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeIdempotentProjectorVanishingBaseChangeTwist.lean#L41-L82

import Mathlib
import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_fd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeIdempotentProjectorVanishingBaseChangeTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep

theorem GlobalTheory.HeightCounting.FormsStep.phiKop_eGT_piKop_eq_zero : ∀ (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S) (i : T.Tw) (j : ℕ)
    (b : Bool) (k : ℕ) (P : PlE D.host),
    1 ≤ j → j ≤ D.R.m → phiLop D S In j k P * eLop D S j * piLop D S In.θ j = 0 →
    phiKop D T S In i j b k P * eGT D T S In.rho In.chi i j b * piKop D T S In i j b = 0 := by sorry
