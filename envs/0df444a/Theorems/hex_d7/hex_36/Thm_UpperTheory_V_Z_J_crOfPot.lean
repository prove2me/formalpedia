-- Prove2me | Theorems.hex_d7.hex_36.Thm_UpperTheory_V_Z_J_crOfPot
-- name    : UpperTheory.V.Z.J.crOfPot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:37:34.212662+00:00
-- url     : https://prove2.me/theorems/d7364734-b0b2-57aa-a941-c8c525ae9795
-- title:
--   J: cr Of Pot
-- statement:
--   The J construction uses the cr Of Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CrOfPot.lean#L87-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CrOfPot.lean#L87-L130

import Definitions.hex_83.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PotCrysOf
import Definitions.hex_cd.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmConj
import Definitions.hex_7e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmRes
import Definitions.hex_06.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_PotMove
import Definitions.hex_f1.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CrOfPot
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Loc

theorem UpperTheory.V.Z.J.crOfPot :
    ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] (A : ValuationSubring Ω) {n : ℕ} (r : G F Ω →* GL (Fin n) (Qbar l)), Continuous r → UpperTheory.V.Af.PotCrysAt r A → ∃ j : Ω →+* Om l, placeJ j = A ∧ ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* GQ l) (ψ : H →* G F Ω), IsOpenEmbedding φ → (∀ h y, φ h (j y) = j (ψ h y)) → ∀ (E' : FinExt l) (r' : H →* GL (Fin n) ↥E'.1), (∀ h a b, (((r' h : Matrix (Fin n) (Fin n) ↥E'.1) a b : ↥E'.1) : Om l) = (r (ψ h) : Matrix (Fin n) (Fin n) (Qbar l)) a b) → ∃ (U : Subgroup H) (_ : U.Normal), IsOpen (U : Set H) ∧ CrOn φ (colRep r') U := by sorry
