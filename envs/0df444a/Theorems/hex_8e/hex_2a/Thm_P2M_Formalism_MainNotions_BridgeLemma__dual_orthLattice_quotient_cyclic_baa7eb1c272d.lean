-- Prove2me | Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:39.217375+00:00
-- url     : https://prove2.me/theorems/8e2ae8db-a8ae-5a84-bd10-c898391c9461
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  dual orth Lattice quotient cyclic baa7eb1c272d: P2 M Formalism Main Notions Bridge Lemma  dual orth Lattice quotient cyclic baa7eb1c272d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  dual orth Lattice quotient cyclic baa7eb1c272d construction uses the P2 M Formalism Main Notions Bridge Lemma  dual orth Lattice quotient cyclic baa7eb1c272d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/InnerMemOneOfMemDualOrthLattice.lean#L102-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/InnerMemOneOfMemDualOrthLattice.lean#L102-L210

import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
import Definitions.hex_c3.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InnerMemOneOfMemDualOrthLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
  (hΛ : Submodule.IsLattice D.host.E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) (hzΛ : F0.z ∈ Λ)
  (hprim : ∀ c : D.host.E, c • F0.z ∈ Lsub Λ (lf D F0) → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c)
  (hT : Tu D u ≠ 0)
local notation "t" => ((Tu D u : ℕ) : D.host.E)
include he hz hΛ hu hzΛ hprim hT

theorem P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d : ∃ w₁ ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X 0).hT (L0X D Λ (lf D F0)),
    (∀ w ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X 0).hT (L0X D Λ (lf D F0)), ∃ a : 𝓞 D.host.E, w + a • w₁ ∈ L0X D Λ (lf D F0)) ∧
    ∀ a : 𝓞 D.host.E, a • w₁ ∈ L0X D Λ (lf D F0) ↔ ((Tu D u : ℕ) : 𝓞 D.host.E) ∣ a := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«dual_orthLattice_quotient_cyclic» := P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d
