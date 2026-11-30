-- Prove2me | Theorems.hex_a7.hex_dc.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_thmB_of_gamma
-- name    : Formalism.MainNotions.LatticeGluingRadicals.d_thmB_of_gamma
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:27:08.922922+00:00
-- url     : https://prove2.me/theorems/a7dc9ae2-502c-5458-80fc-584d4a907fc7
-- title:
--   Lattice Gluing Radicals: d thm B of gamma
-- statement:
--   The Lattice Gluing Radicals construction uses the d thm B of gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L3177-L3222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L3177-L3222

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
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.d_thmB_of_gamma (D : D7) (Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D) (T T' g : ℕ) (F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T)
    (F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (hT : 3 ≤ T) (hT' : 3 ≤ T') (hg : 1 ≤ g)
    (h2' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F') (h2'' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F'')
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (hS D).hT) (hN : d_NormalsAgree Λ F F' F'' β)
    (a b c d : D.host.E) (G1 : d_IsGamma Λ F F' F'' β a b c d)
    (G2 : ∀ p ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (D.host.E × D.host.E)),
      (a * p.1 + b * p.2, c * p.1 + d * p.2) ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (D.host.E × D.host.E)))
    (G3 : ∀ P : Ideal (𝓞 D.host.E), P.IsPrime → ((T : 𝓞 D.host.E) ∈ P ∨ (T' : 𝓞 D.host.E) ∈ P) →
      Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (a - 1) T ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P c T ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P b T' ∧
        Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (d - 1) T') :
    Formalism.MainNotions.S.UnitaryVolumeMass.ThmB D Λ T T' g F F' F'' β := by sorry
