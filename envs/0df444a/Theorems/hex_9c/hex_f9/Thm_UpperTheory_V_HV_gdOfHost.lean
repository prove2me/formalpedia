-- Prove2me | Theorems.hex_9c.hex_f9.Thm_UpperTheory_V_HV_gdOfHost
-- name    : UpperTheory.V.HV.gdOfHost
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:59.771639+00:00
-- url     : https://prove2.me/theorems/9cf98a5d-47b4-5bb2-b8e1-5c04cbe9d682
-- title:
--   HV: gd Of Host
-- statement:
--   The HV construction uses the gd Of Host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/GdOfHost.lean#L37-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/GdOfHost.lean#L37-L94

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_b3.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_KstarRam
import Definitions.hex_b5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Cases
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_primesex
import Definitions.hex_03.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdOfHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.gdOfHost :
    ∀ (h : Host) (t : ℕ), h.Big t → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra (Kstar (pK h.chi)) Ω] (l : ℕ) [Fact l.Prime] (e : ℕ), l ≠ 2 → 0 < e → e < t → h.CaseI l e →
      ∀ (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ → PsiEven e ψ → GD Ω (Kstar (pK h.chi)) l e ψ := by sorry
