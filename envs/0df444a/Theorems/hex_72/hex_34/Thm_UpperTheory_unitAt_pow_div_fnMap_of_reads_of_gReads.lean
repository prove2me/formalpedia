-- Prove2me | Theorems.hex_72.hex_34.Thm_UpperTheory_unitAt_pow_div_fnMap_of_reads_of_gReads
-- name    : UpperTheory.unitAt_pow_div_fnMap_of_reads_of_gReads
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:57:30.3975+00:00
-- url     : https://prove2.me/theorems/72344129-0184-59a5-826d-6de5f02c806d
-- title:
--   Upper Theory: unit At pow div fn Map of reads of g Reads
-- statement:
--   The Upper Theory construction uses the unit At pow div fn Map of reads of g Reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitAtPowDivFnMapOfReadsOfGReads.lean#L60-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitAtPowDivFnMapOfReadsOfGReads.lean#L60-L144

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_c1.hex_4e.Def_Development_AutomorphicArithmetic_DivisorFrames_RegularAtPointExtension
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_3a.hex_d9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitAtPowDivFnMapOfReadsOfGReads
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
open UpperTheory.UnitAtPowers

theorem UpperTheory.unitAt_pow_div_fnMap_of_reads_of_gReads :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime], (p : 𝓞 F) ∈ v.asIdeal → ∀ (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (b : 𝓞 F →+* O), IsUp v ε O b → ∀ (T : Vert.Model O), GlobalTheory.IsNormalScheme T.X → ∀ (μ : Match Y b T) (Q : TrueGeo.Model Y) [IsIntegral Q.X] (g : T.X ⟶ Q.X) (hg : g (genericPoint T.X) ⤳ genericPoint Q.X), Extends μ Q g → ∀ (L : LB T.X), L.IsLB → ∀ (s : L.ι → T.X.functionFieldˣ) (N : LB Q.X), N.IsLB → ∀ (s' : N.ι → Q.X.functionFieldˣ) (l : Ext v → AlgPt Y → ℝ) (m : ℕ), Reads μ v L s l → GReads Q v N s' (fun e y => (m : ℝ) * l e y) → ∀ (x : T.X) (i : L.ι) (i' : N.ι), x ∈ L.U i → g x ∈ N.U i' → UnitAt x ((s i : T.X.functionField) ^ m / SmallSec.fnMap g hg (s' i' : Q.X.functionField)) := by sorry
