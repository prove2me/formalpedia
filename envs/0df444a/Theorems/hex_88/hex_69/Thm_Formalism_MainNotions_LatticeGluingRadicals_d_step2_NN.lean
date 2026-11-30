-- Prove2me | Theorems.hex_88.hex_69.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_step2_NN
-- name    : Formalism.MainNotions.LatticeGluingRadicals.d_step2_NN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:12:15.510716+00:00
-- url     : https://prove2.me/theorems/88691b72-2ffe-5ce0-bf40-cdacaa960894
-- title:
--   Lattice Gluing Radicals: d step2 NN
-- statement:
--   The Lattice Gluing Radicals construction uses the d step2 NN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4299-L4346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4299-L4346

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Tn Tn' : ℕ} {F : LFlag S r (Tn : E)} {F' F'' : LFlag S r (Tn' : E)}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {β : S.V ≃ₗ[E] S.V}

theorem Formalism.MainNotions.LatticeGluingRadicals.d_step2_NN (H : d_TermHyp Λ g F F') (P : HeightOneSpectrum (𝓞 E))
    (hgP : (g : 𝓞 E) ∉ P.asIdeal) {al al' : E} (hal : d_PInt P ((Tn : E) * al))
    (hal' : d_PInt P ((Tn' : E) * al')) {y y' : S.V}
    (hy : y ∈ Ylift Λ F F') (hy' : y' ∈ Ylift' Λ F F') (h : SgRel F F' y y' al al') :
    d_NN Λ g F F' P (-al) al' y y' := by sorry
