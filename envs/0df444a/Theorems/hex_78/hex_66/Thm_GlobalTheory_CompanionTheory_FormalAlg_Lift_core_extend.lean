-- Prove2me | Theorems.hex_78.hex_66.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_core_extend
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.core_extend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:08:28.756859+00:00
-- url     : https://prove2.me/theorems/78662eb4-10c2-45e3-a3fe-5296f7ae39b8
-- title:
--   Lift: core extend
-- statement:
--   The Lift construction uses the core extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L428-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L428-L472

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {N : LB X} {d : ℤ} {V : X.Opens}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.core_extend (hN : N.IsLB) (hV : IsAffineOpen V) (τ σ : SecOn (pw N d) V)
    (y : SecOn (pw N (-d)) V) (hy : secMulOn rfl τ y = oneOn N (add_neg_cancel d) V)
    {V' : X.Opens} (h : V' ≤ V) (hσ : V' = nvl σ) (u : SecOn (pw N d) V')
    (hu : nvl (u - SecOn.restrict (pw N d) h σ) = ⊥) (t : ℤ) (b : SecOn (pw N (d * t)) V') :
    ∃ (k : ℕ) (a : SecOn (pw N (d * (t + k))) V), ∀ i : N.ι,
      cd (SecOn.restrict (pw N (d * (t + k))) h a) i = cd b i * cd u i ^ k := by sorry
