-- Prove2me | Theorems.hex_84.hex_d7.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_intPol_of_coeff
-- name    : Formalism.MainNotions.ColumnSystems.Pf.mem_intPol_of_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:08.343772+00:00
-- url     : https://prove2.me/theorems/84d70053-4b4c-5f48-b632-c3c78be49aa0
-- title:
--   Pf: mem int Pol of coeff
-- statement:
--   The Pf construction uses the mem int Pol of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L11-L20

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.ColumnSystems.Pf.mem_intPol_of_coeff {O : Type} [CommRing O] [IsDomain O] {σ : Type} (P : MvPolynomial σ (KK O))
    (h : ∀ μ, ∃ c : O, P.coeff μ = algebraMap O (KK O) c) : P ∈ IntPol O σ := by sorry
