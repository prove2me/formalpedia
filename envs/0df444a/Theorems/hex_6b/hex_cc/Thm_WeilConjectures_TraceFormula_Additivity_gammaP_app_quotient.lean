-- Prove2me | Theorems.hex_6b.hex_cc.Thm_WeilConjectures_TraceFormula_Additivity_gammaP_app_quotient
-- name    : WeilConjectures.TraceFormula.Additivity.gammaP_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:25.703156+00:00
-- url     : https://prove2.me/theorems/6bcc063a-fa82-500f-a8de-62745e266cb3
-- title:
--   The derived comparison map on a complex is induced by the termwise map
-- statement:
--   In the setting of `AdditivityLinkTheta` ($P:C\to C'$ additive, $\gamma:F\to F'\circ P$), for every bounded-below complex $L$ of $C$, the component of `gammaP P γ` at the image of $L$ in the homotopy category is the image of `gammaPlus P γ L` in the homotopy category of $D$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_c1.Def_WeilConjectures_TraceFormula_AdditivityLinkTheta

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Additivity
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open WeilConjectures.TraceFormula.Proj
variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive]
  (γ : F ⟶ P ⋙ F')
omit [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Additivity.gammaP_app_quotient (L : CochainComplex.Plus C) :
    (gammaP P γ).app ((HomotopyCategory.Plus.quotient C).obj L) =
      (HomotopyCategory.Plus.quotient D).map (gammaPlus P γ L) := by sorry
