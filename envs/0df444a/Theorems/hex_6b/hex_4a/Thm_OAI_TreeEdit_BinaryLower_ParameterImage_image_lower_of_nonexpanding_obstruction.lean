-- Prove2me | Theorems.hex_6b.hex_4a.Thm_OAI_TreeEdit_BinaryLower_ParameterImage_image_lower_of_nonexpanding_obstruction
-- name    : OAI.TreeEdit.BinaryLower.ParameterImage.image_lower_of_nonexpanding_obstruction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:02:47.67684+00:00
-- url     : https://prove2.me/theorems/6b4a12b0-ee42-471f-9007-660d1f68015b
-- title:
--   Distortion lower bounds for images of parameter spaces
-- statement:
--   For a finite set $X$ with a distance $\rho$ (nonnegative, zero on the diagonal, positive off it) and $f:X\to\ell_1$, the distortion of $f$ is $\sup_{x\ne y}\frac{\|f(x)-f(y)\|}{\rho(x,y)}\cdot\sup_{x\ne y}\frac{\rho(x,y)}{\|f(x)-f(y)\|}$, and $c_1(X,\rho)$ is the infimum over injective $f$. Let $G:A\to X$ take at least two values, and $D\in\mathbb R$. Suppose that whenever $F:A\to\ell_1$ and $C>0$ satisfy
--   $$
--   \frac{\rho(G a,G b)}C\le\|F(a)-F(b)\|\le\rho(G a,G b)\quad\text{for all }a,b,
--   $$
--   we have $D\le C$. Then the image $G(A)$ has at least two points and $c_1(G(A),\rho)\ge D$.
--
--   Obstructions for maps defined on the parameter space give distortion lower bounds for its image.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/ParameterImage.lean#L33-L57

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.ParameterImage
variable {A X : Type*} [Fintype A]

theorem OAI.TreeEdit.BinaryLower.ParameterImage.image_lower_of_nonexpanding_obstruction
    (G : A → X) (hG : ∃ a b, G a ≠ G b)
    (ρ : X → X → ℝ) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hdiag : ∀ x, ρ x x = 0) (hpos : ∀ x y, x ≠ y → 0 < ρ x y)
    (D : ℝ)
    (hobstruction : ∀ (F : A → RealL1) (C : ℝ), 0 < C →
      (∀ a b, ρ (G a) (G b) / C ≤ ‖F a - F b‖ ∧
        ‖F a - F b‖ ≤ ρ (G a) (G b)) → D ≤ C) :
    2 ≤ (image G).card ∧
      D ≤ c1 {x : X // x ∈ image G} (fun x y => ρ x.val y.val) := by sorry
