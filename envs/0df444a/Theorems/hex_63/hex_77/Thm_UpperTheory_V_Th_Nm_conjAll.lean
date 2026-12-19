-- Prove2me | Theorems.hex_63.hex_77.Thm_UpperTheory_V_Th_Nm_conjAll
-- name    : UpperTheory.V.Th.Nm.conjAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:26:09.037918+00:00
-- url     : https://prove2.me/theorems/6377b291-b7fc-5cd4-93d3-434dba3c3432
-- title:
--   Nm: conj All
-- statement:
--   The Nm construction uses the conj All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/ConjAll.lean#L5-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/ConjAll.lean#L5-L82

import Definitions.hex_28.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_CjApply
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_2c.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_ConjAll
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th UpperTheory.V.Th.Nm GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.Nm.conjAll :
    ∀ {l : ℕ} [Fact l.Prime] {n : ℕ} (F : GFrame l) (c : Coef l) (ρ : F.G₀ →* GL (Fin n) (Qbar l)) (P Q P' : GL (Fin n) (Qbar l)), (P' : Matrix (Fin n) (Fin n) (Qbar l)) = (Q : Matrix (Fin n) (Fin n) (Qbar l))ᵀ * P * Q → (Continuous ρ → Continuous (cj Q ρ)) ∧ (Submodule.span (Qbar l) (Set.range (mat ρ)) = ⊤ → Submodule.span (Qbar l) (Set.range (mat (cj Q ρ))) = ⊤) ∧ (F.IsForm c.O n ρ P → F.IsForm c.O n (cj Q ρ) P') ∧ GDet.ofRep (mat (cj Q ρ)) = GDet.ofRep (mat ρ) ∧ (∀ g, (mat (cj Q ρ) g).charpoly = (mat ρ g).charpoly) ∧ (∀ S, DetQ F c.O ρ P S → DetQ F c.O (cj Q ρ) P' S) ∧ ∀ I ψ z, IsOrdCoc F ρ P I ψ z → IsOrdCoc F (cj Q ρ) P' I ψ fun g => ((Q⁻¹ : GL (Fin n) (Qbar l)) : Matrix (Fin n) (Fin n) (Qbar l)) * z g * Q := by sorry
