-- Prove2me | Theorems.hex_64.hex_85.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_inLie_of_cochar
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.inLie_of_cochar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:57.876986+00:00
-- url     : https://prove2.me/theorems/648554b2-cffc-57d3-99fa-9cb79f656f12
-- title:
--   Coch Lie: in Lie of cochar
-- statement:
--   The Coch Lie construction uses the in Lie of cochar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L101-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L101-L172

import Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
import Definitions.hex_7d.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_PCocharToLie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.Div PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie

theorem PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.inLie_of_cochar {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] [IsAlgClosed K']
    [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K') (hP : IsUnit P.det) (k : ι → ℤ)
    (f : MvPolynomial (ι × ι) K)
    (hf : ∀ t : K', t ≠ 0 → MvPolynomial.eval
      (fun p : ι × ι => (P * Matrix.diagonal (fun j => t ^ (k j)) * P⁻¹) p.1 p.2)
        (MvPolynomial.map (algebraMap K K') f) = 0) :
    ∑ p : ι × ι, algebraMap K K'
        (MvPolynomial.eval (fun q : ι × ι => (1 : Matrix ι ι K) q.1 q.2) (MvPolynomial.pderiv p f)) *
      (P * Matrix.diagonal (fun j => ((k j : ℤ) : K')) * P⁻¹) p.1 p.2 = 0 := by sorry
