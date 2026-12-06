-- Prove2me | Theorems.hex_96.hex_4d.Thm_P2M_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_eval__dual_a9b66196ae30
-- name    : P2M_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_eval__dual_a9b66196ae30
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:57.918034+00:00
-- url     : https://prove2.me/theorems/964d9fb0-6ab5-5552-bf63-b3af99d8ed3c
-- title:
--   P2 M Positivity Theory Automorphic Galois Hodge Tate Div Coch Lie eval  dual a9b66196ae30: P2 M Positivity Theory Automorphic Galois Hodge Tate Div Coch Lie eval  dual a9b66196ae30
-- statement:
--   The P2 M Positivity Theory Automorphic Galois Hodge Tate Div Coch Lie eval  dual a9b66196ae30 construction uses the P2 M Positivity Theory Automorphic Galois Hodge Tate Div Coch Lie eval  dual a9b66196ae30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L9-L39

import Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
import Definitions.hex_7d.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_PCocharToLie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem P2M_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_eval__dual_a9b66196ae30 {R K σ : Type} [CommRing R] [Field K] [Fintype σ] (φ : R →+* K)
    (x v : σ → K) (f : MvPolynomial σ R) :
    MvPolynomial.eval₂ ((algebraMap K (DualNumber K)).comp φ)
        (fun i => algebraMap K (DualNumber K) (x i) + DualNumber.eps * algebraMap K (DualNumber K) (v i)) f =
      algebraMap K (DualNumber K) (MvPolynomial.eval₂ φ x f) +
        DualNumber.eps * algebraMap K (DualNumber K)
          (∑ i, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i f) * v i) := by sorry

alias «PositivityTheory».«AutomorphicGaloisHodgeTate».«Div».«CochLie».«eval₂_dual» := P2M_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_eval__dual_a9b66196ae30
