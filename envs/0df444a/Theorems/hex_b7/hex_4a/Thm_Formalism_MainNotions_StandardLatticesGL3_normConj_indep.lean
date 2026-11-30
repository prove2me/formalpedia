-- Prove2me | Theorems.hex_b7.hex_4a.Thm_Formalism_MainNotions_StandardLatticesGL3_normConj_indep
-- name    : Formalism.MainNotions.StandardLatticesGL3.normConj_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:24:36.557304+00:00
-- url     : https://prove2.me/theorems/b74a36cc-0a71-5905-a77c-c8f18e3eff50
-- title:
--   Standard Lattices GL3: norm Conj indep
-- statement:
--   The Standard Lattices GL3 construction uses the norm Conj indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLatticesGL3.lean#L749-L764
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLatticesGL3.lean#L749-L764

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise

theorem Formalism.MainNotions.StandardLatticesGL3.normConj_indep (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (hc : Crv D cc δ)
    (h0 : t0Ex D) (hn : useNorm D) (ht : natTie D cc δ e) :
    ∀ N N' L₁ L₁' L₂ L₂', admitted D N N' L₁ L₁' → admitted D N N' L₂ L₂' →
    ∀ (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M], DataIn D (tor0 D cc δ) M →
      CoefIn D (e N N' L₁ L₁') M → CoefIn D (e N N' L₂ L₂') M → ∀ ρ : M →ₐ[ℚ] ℂ,
        normSq D (torConj D (tor0 D cc δ) M ρ) (La D (torConj D (tor0 D cc δ) M ρ) L₁ L₁')
            (fnConj D M ρ (e N N' L₁ L₁')) =
          normSq D (torConj D (tor0 D cc δ) M ρ) (La D (torConj D (tor0 D cc δ) M ρ) L₂ L₂')
            (fnConj D M ρ (e N N' L₂ L₂')) := by sorry
