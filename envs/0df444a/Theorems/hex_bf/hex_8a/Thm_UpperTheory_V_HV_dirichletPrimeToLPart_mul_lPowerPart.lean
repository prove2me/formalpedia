-- Prove2me | Theorems.hex_bf.hex_8a.Thm_UpperTheory_V_HV_dirichletPrimeToLPart_mul_lPowerPart
-- name    : UpperTheory.V.HV.dirichletPrimeToLPart_mul_lPowerPart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:49.044666+00:00
-- url     : https://prove2.me/theorems/bf8a434f-c7c0-5c5c-9ce8-a564a1ae63d0
-- title:
--   HV: dirichlet Prime To LPart mul l Power Part
-- statement:
--   The HV construction uses the dirichlet Prime To LPart mul l Power Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/DirichletPrimeToLPartMulLPowerPart.lean#L108-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/DirichletPrimeToLPartMulLPowerPart.lean#L108-L108

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base UpperTheory.Top
open UpperTheory UpperTheory.V UpperTheory.V.HV
attribute [instance] Coef.dvr Coef.fin
variable {O : Type} [CommRing O] {N : ℕ}

theorem UpperTheory.V.HV.dirichletPrimeToLPart_mul_lPowerPart (l : ℕ) (ψ : DirichletCharacter O N) : th0 l ψ * kap l ψ = ψ := by sorry
