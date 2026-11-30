-- Prove2me | Theorems.hex_78.hex_ab.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_thmA_deg
-- name    : Formalism.MainNotions.LatticeGluingRadicals.m_thmA_deg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:49.337154+00:00
-- url     : https://prove2.me/theorems/78ab0cb4-3088-52b3-9d0d-3b87d70607de
-- title:
--   Lattice Gluing Radicals: m thm A deg
-- statement:
--   The Lattice Gluing Radicals construction uses the m thm A deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1346-L1381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1346-L1381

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.LatticeGluingRadicals.m_thmA_deg (D : D7) (Λ : VanishingOnXAndXPlusGluing.LatS D) (g : ℕ) (hg : 0 < g) {T T' : ℕ} (hT : 0 < T) (F : VanishingOnXAndXPlusGluing.FlS D T)
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V) (W : Submodule D.host.E (hS D).V)
    (hA2 : VanishingOnXAndXPlusGluing.LatticeSpanEquality D Λ g F F' F'' β W)
    (hK₁ : ∀ τ : D.host.E →+* ℂ, 0 < onePlusChSh T T' F F' τ)
    (hK₂ : ∀ τ : D.host.E →+* ℂ, 0 < onePlusChSh T T' F F'' τ)
    (P₁ P₂ dQ₁ dQ₂ Nr₁ Nr₂ : ℝ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hQ₁ : 0 < dQ₁) (hQ₂ : 0 < dQ₂)
    (hN₁ : 0 < Nr₁) (hN₂ : 0 < Nr₂)
    (e₁ : latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F')) = P₁ * dQ₁)
    (e₂ : latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F'')) = P₂ * dQ₂)
    (l₁ : latDet (hS D) (La Λ g F F') * (iIdx Λ g F F' : ℝ) ^ 2 ≤ G0 Λ g F F' / Nr₁)
    (l₂ : latDet (hS D) (La Λ g F F'') * (iIdx Λ g F F'' : ℝ) ^ 2 ≤ G0 Λ g F F'' / Nr₂)
    (p₁ : (T : ℝ) ^ D.R.f / (Nr₂ * placeProd (fun τ : D.host.E →+* ℂ => onePlusChSh T T' F F'' τ) ^ 2) ≤ P₁)
    (p₂ : (T : ℝ) ^ D.R.f / (Nr₁ * placeProd (fun τ : D.host.E →+* ℂ => onePlusChSh T T' F F' τ) ^ 2) ≤ P₂)
    (q : (g : ℝ) ^ (2 * D.R.f * (s0 Λ F F' F'' β D.R.k - 2)) ≤
      4 ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) * dQ₁ * dQ₂) :
    latDet (hS D) (Mlat Λ F F' F'' β g) * (iIdx Λ g F F' : ℝ) * (iIdx Λ g F F'' : ℝ) ≤
      (2 / (g : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 2) * D.R.f) *
        Real.sqrt (G0 Λ g F F' * G0 Λ g F F'') * ((T : ℝ) ^ D.R.f)⁻¹ *
        placeProd (fun τ : D.host.E →+* ℂ => onePlusChSh T T' F F' τ * onePlusChSh T T' F F'' τ) := by sorry
