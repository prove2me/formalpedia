-- Prove2me | Theorems.hex_68.hex_61.Thm_UpperTheory_V_HV_hostOdd
-- name    : UpperTheory.V.HV.hostOdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:01:57.525313+00:00
-- url     : https://prove2.me/theorems/68619aba-35cf-5bff-9f86-987937c684e1
-- title:
--   HV: host Odd
-- statement:
--   The HV construction uses the host Odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostOdd.lean#L70-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostOdd.lean#L70-L111

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Definitions.hex_cc.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrdProjNDvd
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_ce.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompOrd
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.hostOdd :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ →
      (Odd (orderOf ψ) → orderOf ψ ∣ ordCompl[2] h.o ∧ psi2 ψ = 1 ∧ c2 ψ = 0 ∧ Odd ψ.conductor ∧ ψ.conductor ∣ h.q) ∧
      ∀ l, l.Prime → l ≠ 2 → l ≠ h.q1 → l ≠ h.d → Odd (orderOf (chiP l ψ)) → ψ.conductor ∣ h.q ∧ psi2 ψ = 1 := by sorry
