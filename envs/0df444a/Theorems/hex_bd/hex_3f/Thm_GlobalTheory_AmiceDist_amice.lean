-- Prove2me | Theorems.hex_bd.hex_3f.Thm_GlobalTheory_AmiceDist_amice
-- name    : GlobalTheory.AmiceDist.amice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:16:47.182649+00:00
-- url     : https://prove2.me/theorems/bd3fc7fb-b010-54e0-9d2e-d98e5addfbda
-- title:
--   Amice Dist: amice
-- statement:
--   The Amice Dist construction uses the amice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubOnePowThreeLe.lean#L78-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubOnePowThreeLe.lean#L78-L114

import Mathlib
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
open GlobalTheory GlobalTheory.AmiceDist
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AmiceDist.amice : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (μ : ∀ r : ℕ, ZMod (l ^ r) → Qbar l), (∀ r x, μ r x ∈ c.O) →
    (∀ r (x : ZMod (l ^ r)), μ r x = ∑ x' ∈ Finset.univ.filter
      (fun x' : ZMod (l ^ (r + 1)) => ZMod.castHom (pow_dvd_pow l (Nat.le_succ r)) (ZMod (l ^ r)) x' = x), μ (r + 1) x') →
    ∃ L : PowerSeries (Qbar l), (∀ n, L.coeff n ∈ c.O) ∧ ∀ r, 1 ≤ r → ∀ z : Qbar l, z ^ (l ^ r) = 1 →
      Cg (2 * r) (tval L (l ^ (3 * r)) z) (∑ x : ZMod (l ^ r), μ r x * z ^ x.val) := by sorry
