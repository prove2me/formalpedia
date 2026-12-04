-- Prove2me | Theorems.hex_75.hex_31.Thm_P2M_GlobalTheory_TrEll_star__star__of_invol_86337f68b623
-- name    : P2M_GlobalTheory_TrEll_star__star__of_invol_86337f68b623
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:51.862373+00:00
-- url     : https://prove2.me/theorems/7531b2eb-3048-52a8-ab98-17ae32bd49dc
-- title:
--   P2 M Global Theory Tr Ell star  star  of invol 86337f68b623: P2 M Global Theory Tr Ell star  star  of invol 86337f68b623
-- statement:
--   The P2 M Global Theory Tr Ell star  star  of invol 86337f68b623 construction uses the P2 M Global Theory Tr Ell star  star  of invol 86337f68b623 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StarStarOfInvol.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StarStarOfInvol.lean#L11-L20

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarStarOfInvol
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TrEll

theorem P2M_GlobalTheory_TrEll_star__star__of_invol_86337f68b623 {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} (hσ : ∀ e, σ (σ e) = e)
    {n : ℕ} (P : PPol σ n) (l : Fld P) : star' P (star' P l) = l := by sorry

alias «GlobalTheory».«TrEll».«star'_star'_of_invol» := P2M_GlobalTheory_TrEll_star__star__of_invol_86337f68b623
