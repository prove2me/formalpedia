-- Prove2me | Theorems.hex_c7.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_prefix_740
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.prefix_740
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T11:36:20.660803+00:00
-- url     : https://prove2.me/theorems/c7d5dea6-32bd-5245-a78c-dd6ff9af4f5a
-- title:
--   prefix_740
-- statement:
--   The unchanged original evaluation prefix theorem; a bounded source-proof chunk.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/DirectCoefficientEvaluationBlock31.lean; Git blob f1a4eb757fc99500d3d301fadd202d2158ad487a; source SHA-256 ef1102f89334a0550a7d807a563770986414ac73dec15daa716adc6108df802b; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations; mechanical namespace/import port only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_68.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_prefix_720
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.prefix_740 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 740) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu), (v198 B thetaQ p tau mu), (v199 B thetaQ p tau mu), (v200 B thetaQ p tau mu), (v201 B thetaQ p tau mu), (v202 B thetaQ p tau mu), (v203 B thetaQ p tau mu), (v204 B thetaQ p tau mu), (v205 B thetaQ p tau mu), (v206 B thetaQ p tau mu), (v207 B thetaQ p tau mu), (v208 B thetaQ p tau mu), (v209 B thetaQ p tau mu), (v210 B thetaQ p tau mu), (v211 B thetaQ p tau mu), (v212 B thetaQ p tau mu), (v213 B thetaQ p tau mu), (v214 B thetaQ p tau mu), (v215 B thetaQ p tau mu), (v216 B thetaQ p tau mu), (v217 B thetaQ p tau mu), (v218 B thetaQ p tau mu), (v219 B thetaQ p tau mu), (v220 B thetaQ p tau mu), (v221 B thetaQ p tau mu), (v222 B thetaQ p tau mu), (v223 B thetaQ p tau mu), (v224 B thetaQ p tau mu), (v225 B thetaQ p tau mu), (v226 B thetaQ p tau mu), (v227 B thetaQ p tau mu), (v228 B thetaQ p tau mu), (v229 B thetaQ p tau mu), (v230 B thetaQ p tau mu), (v231 B thetaQ p tau mu), (v232 B thetaQ p tau mu), (v233 B thetaQ p tau mu), (v234 B thetaQ p tau mu), (v235 B thetaQ p tau mu), (v236 B thetaQ p tau mu), (v237 B thetaQ p tau mu), (v238 B thetaQ p tau mu), (v239 B thetaQ p tau mu), (v240 B thetaQ p tau mu), (v241 B thetaQ p tau mu), (v242 B thetaQ p tau mu), (v243 B thetaQ p tau mu), (v244 B thetaQ p tau mu), (v245 B thetaQ p tau mu), (v246 B thetaQ p tau mu), (v247 B thetaQ p tau mu), (v248 B thetaQ p tau mu), (v249 B thetaQ p tau mu), (v250 B thetaQ p tau mu), (v251 B thetaQ p tau mu), (v252 B thetaQ p tau mu), (v253 B thetaQ p tau mu), (v254 B thetaQ p tau mu), (v255 B thetaQ p tau mu), (v256 B thetaQ p tau mu), (v257 B thetaQ p tau mu), (v258 B thetaQ p tau mu), (v259 B thetaQ p tau mu), (v260 B thetaQ p tau mu), (v261 B thetaQ p tau mu), (v262 B thetaQ p tau mu), (v263 B thetaQ p tau mu), (v264 B thetaQ p tau mu), (v265 B thetaQ p tau mu), (v266 B thetaQ p tau mu), (v267 B thetaQ p tau mu), (v268 B thetaQ p tau mu), (v269 B thetaQ p tau mu), (v270 B thetaQ p tau mu), (v271 B thetaQ p tau mu), (v272 B thetaQ p tau mu), (v273 B thetaQ p tau mu), (v274 B thetaQ p tau mu), (v275 B thetaQ p tau mu), (v276 B thetaQ p tau mu), (v277 B thetaQ p tau mu), (v278 B thetaQ p tau mu), (v279 B thetaQ p tau mu), (v280 B thetaQ p tau mu), (v281 B thetaQ p tau mu), (v282 B thetaQ p tau mu), (v283 B thetaQ p tau mu), (v284 B thetaQ p tau mu), (v285 B thetaQ p tau mu), (v286 B thetaQ p tau mu), (v287 B thetaQ p tau mu), (v288 B thetaQ p tau mu), (v289 B thetaQ p tau mu), (v290 B thetaQ p tau mu), (v291 B thetaQ p tau mu), (v292 B thetaQ p tau mu), (v293 B thetaQ p tau mu), (v294 B thetaQ p tau mu), (v295 B thetaQ p tau mu), (v296 B thetaQ p tau mu), (v297 B thetaQ p tau mu), (v298 B thetaQ p tau mu), (v299 B thetaQ p tau mu), (v300 B thetaQ p tau mu), (v301 B thetaQ p tau mu), (v302 B thetaQ p tau mu), (v303 B thetaQ p tau mu), (v304 B thetaQ p tau mu), (v305 B thetaQ p tau mu), (v306 B thetaQ p tau mu), (v307 B thetaQ p tau mu), (v308 B thetaQ p tau mu), (v309 B thetaQ p tau mu), (v310 B thetaQ p tau mu), (v311 B thetaQ p tau mu), (v312 B thetaQ p tau mu), (v313 B thetaQ p tau mu), (v314 B thetaQ p tau mu), (v315 B thetaQ p tau mu), (v316 B thetaQ p tau mu), (v317 B thetaQ p tau mu), (v318 B thetaQ p tau mu), (v319 B thetaQ p tau mu), (v320 B thetaQ p tau mu), (v321 B thetaQ p tau mu), (v322 B thetaQ p tau mu), (v323 B thetaQ p tau mu), (v324 B thetaQ p tau mu), (v325 B thetaQ p tau mu), (v326 B thetaQ p tau mu), (v327 B thetaQ p tau mu), (v328 B thetaQ p tau mu), (v329 B thetaQ p tau mu), (v330 B thetaQ p tau mu), (v331 B thetaQ p tau mu), (v332 B thetaQ p tau mu), (v333 B thetaQ p tau mu), (v334 B thetaQ p tau mu), (v335 B thetaQ p tau mu), (v336 B thetaQ p tau mu), (v337 B thetaQ p tau mu), (v338 B thetaQ p tau mu), (v339 B thetaQ p tau mu), (v340 B thetaQ p tau mu), (v341 B thetaQ p tau mu), (v342 B thetaQ p tau mu), (v343 B thetaQ p tau mu), (v344 B thetaQ p tau mu), (v345 B thetaQ p tau mu), (v346 B thetaQ p tau mu), (v347 B thetaQ p tau mu), (v348 B thetaQ p tau mu), (v349 B thetaQ p tau mu), (v350 B thetaQ p tau mu), (v351 B thetaQ p tau mu), (v352 B thetaQ p tau mu), (v353 B thetaQ p tau mu), (v354 B thetaQ p tau mu), (v355 B thetaQ p tau mu), (v356 B thetaQ p tau mu), (v357 B thetaQ p tau mu), (v358 B thetaQ p tau mu), (v359 B thetaQ p tau mu), (v360 B thetaQ p tau mu), (v361 B thetaQ p tau mu), (v362 B thetaQ p tau mu), (v363 B thetaQ p tau mu), (v364 B thetaQ p tau mu), (v365 B thetaQ p tau mu), (v366 B thetaQ p tau mu), (v367 B thetaQ p tau mu), (v368 B thetaQ p tau mu), (v369 B thetaQ p tau mu), (v370 B thetaQ p tau mu), (v371 B thetaQ p tau mu), (v372 B thetaQ p tau mu), (v373 B thetaQ p tau mu), (v374 B thetaQ p tau mu), (v375 B thetaQ p tau mu), (v376 B thetaQ p tau mu), (v377 B thetaQ p tau mu), (v378 B thetaQ p tau mu), (v379 B thetaQ p tau mu), (v380 B thetaQ p tau mu), (v381 B thetaQ p tau mu), (v382 B thetaQ p tau mu), (v383 B thetaQ p tau mu), (v384 B thetaQ p tau mu), (v385 B thetaQ p tau mu), (v386 B thetaQ p tau mu), (v387 B thetaQ p tau mu), (v388 B thetaQ p tau mu), (v389 B thetaQ p tau mu), (v390 B thetaQ p tau mu), (v391 B thetaQ p tau mu), (v392 B thetaQ p tau mu), (v393 B thetaQ p tau mu), (v394 B thetaQ p tau mu), (v395 B thetaQ p tau mu), (v396 B thetaQ p tau mu), (v397 B thetaQ p tau mu), (v398 B thetaQ p tau mu), (v399 B thetaQ p tau mu), (v400 B thetaQ p tau mu), (v401 B thetaQ p tau mu), (v402 B thetaQ p tau mu), (v403 B thetaQ p tau mu), (v404 B thetaQ p tau mu), (v405 B thetaQ p tau mu), (v406 B thetaQ p tau mu), (v407 B thetaQ p tau mu), (v408 B thetaQ p tau mu), (v409 B thetaQ p tau mu), (v410 B thetaQ p tau mu), (v411 B thetaQ p tau mu), (v412 B thetaQ p tau mu), (v413 B thetaQ p tau mu), (v414 B thetaQ p tau mu), (v415 B thetaQ p tau mu), (v416 B thetaQ p tau mu), (v417 B thetaQ p tau mu), (v418 B thetaQ p tau mu), (v419 B thetaQ p tau mu), (v420 B thetaQ p tau mu), (v421 B thetaQ p tau mu), (v422 B thetaQ p tau mu), (v423 B thetaQ p tau mu), (v424 B thetaQ p tau mu), (v425 B thetaQ p tau mu), (v426 B thetaQ p tau mu), (v427 B thetaQ p tau mu), (v428 B thetaQ p tau mu), (v429 B thetaQ p tau mu), (v430 B thetaQ p tau mu), (v431 B thetaQ p tau mu), (v432 B thetaQ p tau mu), (v433 B thetaQ p tau mu), (v434 B thetaQ p tau mu), (v435 B thetaQ p tau mu), (v436 B thetaQ p tau mu), (v437 B thetaQ p tau mu), (v438 B thetaQ p tau mu), (v439 B thetaQ p tau mu), (v440 B thetaQ p tau mu), (v441 B thetaQ p tau mu), (v442 B thetaQ p tau mu), (v443 B thetaQ p tau mu), (v444 B thetaQ p tau mu), (v445 B thetaQ p tau mu), (v446 B thetaQ p tau mu), (v447 B thetaQ p tau mu), (v448 B thetaQ p tau mu), (v449 B thetaQ p tau mu), (v450 B thetaQ p tau mu), (v451 B thetaQ p tau mu), (v452 B thetaQ p tau mu), (v453 B thetaQ p tau mu), (v454 B thetaQ p tau mu), (v455 B thetaQ p tau mu), (v456 B thetaQ p tau mu), (v457 B thetaQ p tau mu), (v458 B thetaQ p tau mu), (v459 B thetaQ p tau mu), (v460 B thetaQ p tau mu), (v461 B thetaQ p tau mu), (v462 B thetaQ p tau mu), (v463 B thetaQ p tau mu), (v464 B thetaQ p tau mu), (v465 B thetaQ p tau mu), (v466 B thetaQ p tau mu), (v467 B thetaQ p tau mu), (v468 B thetaQ p tau mu), (v469 B thetaQ p tau mu), (v470 B thetaQ p tau mu), (v471 B thetaQ p tau mu), (v472 B thetaQ p tau mu), (v473 B thetaQ p tau mu), (v474 B thetaQ p tau mu), (v475 B thetaQ p tau mu), (v476 B thetaQ p tau mu), (v477 B thetaQ p tau mu), (v478 B thetaQ p tau mu), (v479 B thetaQ p tau mu), (v480 B thetaQ p tau mu), (v481 B thetaQ p tau mu), (v482 B thetaQ p tau mu), (v483 B thetaQ p tau mu), (v484 B thetaQ p tau mu), (v485 B thetaQ p tau mu), (v486 B thetaQ p tau mu), (v487 B thetaQ p tau mu), (v488 B thetaQ p tau mu), (v489 B thetaQ p tau mu), (v490 B thetaQ p tau mu), (v491 B thetaQ p tau mu), (v492 B thetaQ p tau mu), (v493 B thetaQ p tau mu), (v494 B thetaQ p tau mu), (v495 B thetaQ p tau mu), (v496 B thetaQ p tau mu), (v497 B thetaQ p tau mu), (v498 B thetaQ p tau mu), (v499 B thetaQ p tau mu), (v500 B thetaQ p tau mu), (v501 B thetaQ p tau mu), (v502 B thetaQ p tau mu), (v503 B thetaQ p tau mu), (v504 B thetaQ p tau mu), (v505 B thetaQ p tau mu), (v506 B thetaQ p tau mu), (v507 B thetaQ p tau mu), (v508 B thetaQ p tau mu), (v509 B thetaQ p tau mu), (v510 B thetaQ p tau mu), (v511 B thetaQ p tau mu), (v512 B thetaQ p tau mu), (v513 B thetaQ p tau mu), (v514 B thetaQ p tau mu), (v515 B thetaQ p tau mu), (v516 B thetaQ p tau mu), (v517 B thetaQ p tau mu), (v518 B thetaQ p tau mu), (v519 B thetaQ p tau mu), (v520 B thetaQ p tau mu), (v521 B thetaQ p tau mu), (v522 B thetaQ p tau mu), (v523 B thetaQ p tau mu), (v524 B thetaQ p tau mu), (v525 B thetaQ p tau mu), (v526 B thetaQ p tau mu), (v527 B thetaQ p tau mu), (v528 B thetaQ p tau mu), (v529 B thetaQ p tau mu), (v530 B thetaQ p tau mu), (v531 B thetaQ p tau mu), (v532 B thetaQ p tau mu), (v533 B thetaQ p tau mu), (v534 B thetaQ p tau mu), (v535 B thetaQ p tau mu), (v536 B thetaQ p tau mu), (v537 B thetaQ p tau mu), (v538 B thetaQ p tau mu), (v539 B thetaQ p tau mu), (v540 B thetaQ p tau mu), (v541 B thetaQ p tau mu), (v542 B thetaQ p tau mu), (v543 B thetaQ p tau mu), (v544 B thetaQ p tau mu), (v545 B thetaQ p tau mu), (v546 B thetaQ p tau mu), (v547 B thetaQ p tau mu), (v548 B thetaQ p tau mu), (v549 B thetaQ p tau mu), (v550 B thetaQ p tau mu), (v551 B thetaQ p tau mu), (v552 B thetaQ p tau mu), (v553 B thetaQ p tau mu), (v554 B thetaQ p tau mu), (v555 B thetaQ p tau mu), (v556 B thetaQ p tau mu), (v557 B thetaQ p tau mu), (v558 B thetaQ p tau mu), (v559 B thetaQ p tau mu), (v560 B thetaQ p tau mu), (v561 B thetaQ p tau mu), (v562 B thetaQ p tau mu), (v563 B thetaQ p tau mu), (v564 B thetaQ p tau mu), (v565 B thetaQ p tau mu), (v566 B thetaQ p tau mu), (v567 B thetaQ p tau mu), (v568 B thetaQ p tau mu), (v569 B thetaQ p tau mu), (v570 B thetaQ p tau mu), (v571 B thetaQ p tau mu), (v572 B thetaQ p tau mu), (v573 B thetaQ p tau mu), (v574 B thetaQ p tau mu), (v575 B thetaQ p tau mu), (v576 B thetaQ p tau mu), (v577 B thetaQ p tau mu), (v578 B thetaQ p tau mu), (v579 B thetaQ p tau mu), (v580 B thetaQ p tau mu), (v581 B thetaQ p tau mu), (v582 B thetaQ p tau mu), (v583 B thetaQ p tau mu), (v584 B thetaQ p tau mu), (v585 B thetaQ p tau mu), (v586 B thetaQ p tau mu), (v587 B thetaQ p tau mu), (v588 B thetaQ p tau mu), (v589 B thetaQ p tau mu), (v590 B thetaQ p tau mu), (v591 B thetaQ p tau mu), (v592 B thetaQ p tau mu), (v593 B thetaQ p tau mu), (v594 B thetaQ p tau mu), (v595 B thetaQ p tau mu), (v596 B thetaQ p tau mu), (v597 B thetaQ p tau mu), (v598 B thetaQ p tau mu), (v599 B thetaQ p tau mu), (v600 B thetaQ p tau mu), (v601 B thetaQ p tau mu), (v602 B thetaQ p tau mu), (v603 B thetaQ p tau mu), (v604 B thetaQ p tau mu), (v605 B thetaQ p tau mu), (v606 B thetaQ p tau mu), (v607 B thetaQ p tau mu), (v608 B thetaQ p tau mu), (v609 B thetaQ p tau mu), (v610 B thetaQ p tau mu), (v611 B thetaQ p tau mu), (v612 B thetaQ p tau mu), (v613 B thetaQ p tau mu), (v614 B thetaQ p tau mu), (v615 B thetaQ p tau mu), (v616 B thetaQ p tau mu), (v617 B thetaQ p tau mu), (v618 B thetaQ p tau mu), (v619 B thetaQ p tau mu), (v620 B thetaQ p tau mu), (v621 B thetaQ p tau mu), (v622 B thetaQ p tau mu), (v623 B thetaQ p tau mu), (v624 B thetaQ p tau mu), (v625 B thetaQ p tau mu), (v626 B thetaQ p tau mu), (v627 B thetaQ p tau mu), (v628 B thetaQ p tau mu), (v629 B thetaQ p tau mu), (v630 B thetaQ p tau mu), (v631 B thetaQ p tau mu), (v632 B thetaQ p tau mu), (v633 B thetaQ p tau mu), (v634 B thetaQ p tau mu), (v635 B thetaQ p tau mu), (v636 B thetaQ p tau mu), (v637 B thetaQ p tau mu), (v638 B thetaQ p tau mu), (v639 B thetaQ p tau mu), (v640 B thetaQ p tau mu), (v641 B thetaQ p tau mu), (v642 B thetaQ p tau mu), (v643 B thetaQ p tau mu), (v644 B thetaQ p tau mu), (v645 B thetaQ p tau mu), (v646 B thetaQ p tau mu), (v647 B thetaQ p tau mu), (v648 B thetaQ p tau mu), (v649 B thetaQ p tau mu), (v650 B thetaQ p tau mu), (v651 B thetaQ p tau mu), (v652 B thetaQ p tau mu), (v653 B thetaQ p tau mu), (v654 B thetaQ p tau mu), (v655 B thetaQ p tau mu), (v656 B thetaQ p tau mu), (v657 B thetaQ p tau mu), (v658 B thetaQ p tau mu), (v659 B thetaQ p tau mu), (v660 B thetaQ p tau mu), (v661 B thetaQ p tau mu), (v662 B thetaQ p tau mu), (v663 B thetaQ p tau mu), (v664 B thetaQ p tau mu), (v665 B thetaQ p tau mu), (v666 B thetaQ p tau mu), (v667 B thetaQ p tau mu), (v668 B thetaQ p tau mu), (v669 B thetaQ p tau mu), (v670 B thetaQ p tau mu), (v671 B thetaQ p tau mu), (v672 B thetaQ p tau mu), (v673 B thetaQ p tau mu), (v674 B thetaQ p tau mu), (v675 B thetaQ p tau mu), (v676 B thetaQ p tau mu), (v677 B thetaQ p tau mu), (v678 B thetaQ p tau mu), (v679 B thetaQ p tau mu), (v680 B thetaQ p tau mu), (v681 B thetaQ p tau mu), (v682 B thetaQ p tau mu), (v683 B thetaQ p tau mu), (v684 B thetaQ p tau mu), (v685 B thetaQ p tau mu), (v686 B thetaQ p tau mu), (v687 B thetaQ p tau mu), (v688 B thetaQ p tau mu), (v689 B thetaQ p tau mu), (v690 B thetaQ p tau mu), (v691 B thetaQ p tau mu), (v692 B thetaQ p tau mu), (v693 B thetaQ p tau mu), (v694 B thetaQ p tau mu), (v695 B thetaQ p tau mu), (v696 B thetaQ p tau mu), (v697 B thetaQ p tau mu), (v698 B thetaQ p tau mu), (v699 B thetaQ p tau mu), (v700 B thetaQ p tau mu), (v701 B thetaQ p tau mu), (v702 B thetaQ p tau mu), (v703 B thetaQ p tau mu), (v704 B thetaQ p tau mu), (v705 B thetaQ p tau mu), (v706 B thetaQ p tau mu), (v707 B thetaQ p tau mu), (v708 B thetaQ p tau mu), (v709 B thetaQ p tau mu), (v710 B thetaQ p tau mu), (v711 B thetaQ p tau mu), (v712 B thetaQ p tau mu), (v713 B thetaQ p tau mu), (v714 B thetaQ p tau mu), (v715 B thetaQ p tau mu), (v716 B thetaQ p tau mu), (v717 B thetaQ p tau mu), (v718 B thetaQ p tau mu), (v719 B thetaQ p tau mu), (v720 B thetaQ p tau mu), (v721 B thetaQ p tau mu), (v722 B thetaQ p tau mu), (v723 B thetaQ p tau mu), (v724 B thetaQ p tau mu), (v725 B thetaQ p tau mu), (v726 B thetaQ p tau mu), (v727 B thetaQ p tau mu), (v728 B thetaQ p tau mu), (v729 B thetaQ p tau mu), (v730 B thetaQ p tau mu), (v731 B thetaQ p tau mu), (v732 B thetaQ p tau mu), (v733 B thetaQ p tau mu), (v734 B thetaQ p tau mu), (v735 B thetaQ p tau mu), (v736 B thetaQ p tau mu), (v737 B thetaQ p tau mu), (v738 B thetaQ p tau mu), (v739 B thetaQ p tau mu)]) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
