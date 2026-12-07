-- Prove2me | Theorems.hex_6e.hex_75.Thm_UpperTheory_V_Ws_bl
-- name    : UpperTheory.V.Ws.bl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:30.653362+00:00
-- url     : https://prove2.me/theorems/6e75538c-43b2-56da-b75c-81ce89f8e425
-- title:
--   Ws: bl
-- statement:
--   The Ws construction uses the bl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/NotOver.lean#L51-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/NotOver.lean#L51-L128

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_MemMaxIff
import Definitions.hex_bd.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_TwistMul
import Definitions.hex_88.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_TwistPt
import Definitions.hex_d2.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_TwistFlag
import Definitions.hex_e1.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_NoCompl
import Definitions.hex_36.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_AdjointBlockSubmatrixEq
import Definitions.hex_67.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_NotOver
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Bl

theorem UpperTheory.V.Ws.bl :
    CohomologyHyp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ (𝔞 : Amb l) r u, KPair D 𝔞 r u → (∀ g, IsBlock (r g)) →
      Submodule.span 𝔞.K (Set.range fun g => (mapRep 𝔞.toK r g).submatrix ixA ixA) = ⊤ →
      ∃ r' u', KPair D 𝔞 r' u' ∧ BlockExt (mapRep 𝔞.toK r') ∧ ∀ g, (r' g).charpoly = (r g).charpoly := by sorry
