-- Prove2me | Theorems.hex_86.hex_1f.Thm_GlobalTheory_InducedPBW_Equivariant_list_mem
-- name    : GlobalTheory.InducedPBW.Equivariant.list_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:07:22.52768+00:00
-- url     : https://prove2.me/theorems/861f8599-aca5-5c04-9794-7b9a4653f32d
-- title:
--   Equivariant: list mem
-- statement:
--   The Equivariant construction uses the list mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L103-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L103-L114

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Equivariant
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)

theorem GlobalTheory.InducedPBW.Equivariant.list_mem (h : SymbolCongr act) {Y : Mat p q} (hY : IsKC Y) (v : V) (a : List (PIx p q)) :
    cls act v (symU p q (kOnS Y (a.map MvPolynomial.X).prod)) +
      cls act (act Y v) (symU p q (a.map MvPolynomial.X).prod) -
      cls act v (ugι p q Y * ((a.map unitP).map (ugι p q)).prod) ∈ indFlt act a.length := by sorry
