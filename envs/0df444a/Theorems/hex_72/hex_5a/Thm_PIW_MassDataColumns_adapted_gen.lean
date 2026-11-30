-- Prove2me | Theorems.hex_72.hex_5a.Thm_PIW_MassDataColumns_adapted_gen
-- name    : PIW.MassDataColumns.adapted_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:46:13.606628+00:00
-- url     : https://prove2.me/theorems/725ad583-e68a-520d-a46b-37366676aab2
-- title:
--   Mass Data Columns: adapted gen
-- statement:
--   The Mass Data Columns construction uses the adapted gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L100-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L100-L257

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}

theorem PIW.MassDataColumns.adapted_gen (P : GL (Idx r k) K) (c : Idx r k → Idx r k → K) (y : Fin k → Idx r k → K)
    (a : Idx r k → Idx r k → K) (l : Idx r k → K) (o : Idx r k → Fin k → K) (g : K)
    (hac : ∀ s t, ¬ IsW s → ¬ IsW t → a s ⬝ᵥ c t = if t = dlH s then l s else 0)
    (hay : ∀ s i, ¬ IsW s → a s ⬝ᵥ y i = g * o s i)
    (hl0 : ∀ s, ¬ IsW s → l s ≠ 0) (hlinv : ∀ s, ¬ IsW s → (l s)⁻¹ ∈ O)
    (ho : ∀ s i, o s i ∈ O) (hg : g ∈ O)
    (hC : IntO O (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * ofCols (colv c y)))
    (u : K) (huO : u ∈ O)
    (hdet : (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * ofCols (colv c y)).det * u = 1) :
    ∃ Q : GL (Idx r k) K,
      (∀ s, ¬ IsW s → ((Q⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) *ᵥ c s = Pi.single s 1) ∧
      (∀ s, ¬ IsW s → (Q : Matrix (Idx r k) (Idx r k) K)ᵀ *ᵥ a s = l s • Pi.single (dlH s) 1) ∧
      IntO O (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * (Q : Matrix (Idx r k) (Idx r k) K)) ∧
      IntO O (((Q⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * (P : Matrix (Idx r k) (Idx r k) K)) ∧
      ∀ i, ∃ cc : Idx r k → O, (Q : Matrix (Idx r k) (Idx r k) K) *ᵥ Pi.single (wI i) 1 - y i =
        g • ((Q : Matrix (Idx r k) (Idx r k) K) *ᵥ fun s => (cc s : K)) := by sorry
