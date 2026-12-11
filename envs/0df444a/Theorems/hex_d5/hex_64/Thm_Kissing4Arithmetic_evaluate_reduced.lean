-- Prove2me | Theorems.hex_d5.hex_64.Thm_Kissing4Arithmetic_evaluate_reduced
-- name    : Kissing4Arithmetic.evaluate_reduced
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:59:10.13029+00:00
-- url     : https://prove2.me/theorems/d5645f76-c225-5ebc-83da-02bb65231561
-- title:
--   Power-basis identity for the four-dimensional three-point certificate
-- statement:
--   For real inner products $u,v,t$, the integer power-basis table for the four-dimensional kissing certificate evaluates to $161061273600\,(R(u,v,t)+1/9600)$, where $R$ is the reduced symmetric three-point kernel for configurations of 25 vectors. The factor clears denominators and the constant records the strict certificate margin.
-- source:
--   Exact expansion of the F blocks and margin in Zarco’s degree-14 four-dimensional rational certificate (https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json), with the symmetric three-point normalization of Bachoc and Vallentin (https://arxiv.org/abs/math/0608426).

import Definitions.hex_7d.hex_0c.Def_KissingNumberFourThreePointKernel

theorem Kissing4Arithmetic.evaluate_reduced (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.reducedPolynomial u v t =
      161061273600 * (Kissing4Arithmetic.r u v t + 1 / 9600) := by sorry
