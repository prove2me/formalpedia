-- Prove2me | Theorems.hex_5d.hex_f1.Thm_UpperTheory_V_HV_hostTh1
-- name    : UpperTheory.V.HV.hostTh1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:53:10.602667+00:00
-- url     : https://prove2.me/theorems/5df13139-ad20-5090-b8d4-8232e156f6fe
-- title:
--   HV: host Th1
-- statement:
--   The HV construction uses the host Th1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/OrdProjNDvd.lean#L37-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/OrdProjNDvd.lean#L37-L117

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_ce.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompOrd
import Definitions.hex_cc.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrdProjNDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.hostTh1 :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ → ∀ l, l.Prime → l ≠ 2 →
      comp 2 (th0 l ψ) = psi2 ψ ∧ th0 l ψ = psi2 ψ * th1 l ψ ∧ orderOf (th1 l ψ) ∣ 2 * h.o ∧ ¬ l ∣ orderOf (th1 l ψ) ∧
      Odd (th1 l ψ).conductor ∧ (th1 l ψ ^ 2).conductor ∣ h.q ∧ comp 2 (chiP l ψ) = psi2 ψ ∧ comp l (chiP l ψ) = 1 ∧
      ¬ l ∣ orderOf (chiP l ψ) ∧ (∀ r, r.Prime → r ≠ l → comp r (chiP l ψ) = comp r (th0 l ψ)) ∧
      ∀ r, r.Prime → r ≠ 2 → orderOf (comp r (th0 l ψ)) ∣ 2 * h.o := by sorry
