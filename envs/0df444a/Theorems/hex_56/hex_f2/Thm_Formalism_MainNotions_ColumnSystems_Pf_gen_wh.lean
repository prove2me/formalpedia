-- Prove2me | Theorems.hex_56.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_gen_wh
-- name    : Formalism.MainNotions.ColumnSystems.Pf.gen_wh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:53:41.104918+00:00
-- url     : https://prove2.me/theorems/56f22cf2-c904-5cc0-b453-55d23fef808f
-- title:
--   Pf: gen wh
-- statement:
--   The Pf construction uses the gen wh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/GenWh.lean#L91-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/GenWh.lean#L91-L197

import Definitions.hex_78.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDScalLast
import Definitions.hex_38.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_GenWh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.gen_wh (O : Type) [CommRing O] [IsDomain O] [NeZero r] (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ)
    (mm : ℝ) (b : SegBlock s r) (ω : BVar (2 * s + 1) r S.t → ℕ) (ωL : Fin (2 * s + 1 + 1) → ℕ)
    (h1 : ∀ a c, ω (Sum.inl (a, c)) = ωL a)
    (h2 : ∀ l : Fin S.t, ω (Sum.inr (Fin.castSucc l, false)) + ω (Sum.inr (Fin.castSucc l, true)) =
      ωL (finPos (2 * s + 1) (2 * (uTop S l : ℕ))) + ωL (finPos (2 * s + 1) (2 * (uTop S l : ℕ) + 1)))
    (h3 : ω (Sum.inr (Fin.last S.t, false)) + ω (Sum.inr (Fin.last S.t, true)) =
      ωL (Fin.castSucc ⟨2 * s, by omega⟩) + ωL (Fin.last _))
    (jl : Fin (blockData p S aTop aPlus mm b).T.t → ℕ) (jp : ℕ) (hlev : (blockData p S aTop aPlus mm b).LevelOK jl jp)
    (y : MvPolynomial (Fin (2 * s + 1) × Fin r) (KK O))
    (hy : y ∈ Pol (KK O) r ((blockData p S aTop aPlus mm b).lettersAt jl jp).deg)
    (g : MvPolynomial (BVar (2 * s + 1) r (blockData p S aTop aPlus mm b).T.t) (KK O))
    (hG : IsWeightedHomogeneous ω g (((blockData p S aTop aPlus mm b).B - jp) * ωL (Fin.last _))) :
    IsWeightedHomogeneous ω
      ((∏ i, (blockData p S aTop aPlus mm b).Ehat O (r := r) i ^ jl i) * (blockData p S aTop aPlus mm b).Eplus O (r := r) ^ jp *
      (∏ i, X (scalZ (2 * s + 1) r (blockData p S aTop aPlus mm b).T.t (Fin.castSucc i)) ^ (blockData p S aTop aPlus mm b).T.z i) *
      X (scalZ (2 * s + 1) r (blockData p S aTop aPlus mm b).T.t (Fin.last (blockData p S aTop aPlus mm b).T.t)) ^
        (blockData p S aTop aPlus mm b).zPlus *
      rename (chainEmb (2 * s + 1) r (blockData p S aTop aPlus mm b).T.t) y * g) (OmB p S aTop aPlus b ω ωL) := by sorry
